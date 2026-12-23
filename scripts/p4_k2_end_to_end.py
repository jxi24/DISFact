#!/usr/bin/env python3
"""P4 at k = 2, quark channel: hard kernel of the region terms against `coeff` [A.1] and the textbook NLO coefficients.
Standard library only.  Run: python3 -B scripts/p4_k2_end_to_end.py      Notes: NOTES/design-p4-k2-kernel.md

Transliterated from the Lean definitions (hand copy, not extracted): photonSplit [GE.E23b], quarkDensity [G.37.E5],
twoParticleCut [G.37.E17], sphereIntegral [P0.E2.d1], oneParticleCut [G.37.E16], hardMeasure [G.37.E29], couplingSqFactor [H.1],
virtualLoop slices [G.37.E31] (l^- residue done by hand), treeResidue [G.37.E22], disCutCt [G.37.E32r], conv [R.8],
coeffEpsPairing [A.1e], S_eps [R.2].  Not run: graph enumeration, routing, labellings, the i0 limit.
Traces are exact (Fraction) in d = 4 - 2 eps with rational eps; endpoint integrals are Beta functions (the continuation endpointDR).
Everything is divided by C_F e_f^2 and is a coefficient of a_s = (g_s/4pi)^2.
"""
import functools
import math
from fractions import Fraction as Fr
G = math.gamma
def B(a, b): return G(a) * G(b) / G(a + b)
PI = math.pi

# --- d-dimensional traces: a word is a list of vectors ('v', {basis: coeff}) and labels ('i', name) ---
def trace(word, d, dot):
    pairs = [(j - i, i, j) for i, a in enumerate(word) if a[0] == 'i' for j in range(i + 1, len(word)) if word[j] == a]
    if pairs:                                          # contract the closest pair: a b = 2 a.b - b a
        _, i, j = min(pairs); a, b = word[i], word[i + 1]
        if j == i + 1: return d * trace(word[:i] + word[j + 1:], d, dot)
        t = word[:i] + word[i + 2:]
        return 2 * trace(t[:j - 2] + [b] + t[j - 1:], d, dot) - trace(word[:i] + [b, a] + word[i + 2:], d, dot)
    n = len(word)
    if n == 0: return Fr(4)
    if n % 2: return Fr(0)
    return sum((-1) ** (j - 1) * dot(word[0][1], word[j][1]) * trace(word[1:j] + word[j + 1:], d, dot) for j in range(1, n))

def mkdot(gram):
    def dot(a, b): return sum(x * y * gram[min(i, j), max(i, j)] for i, x in a.items() for j, y in b.items())
    return dot
def V(**c): return ('v', {k: Fr(v) for k, v in c.items()})
A, M = ('i', 'a'), ('i', 'm')

def split(d, P2, Pq, Q2, i):
    Pt2 = P2 + Pq ** 2 / Q2
    return (1 / (d - 2), 1 / ((d - 2) * Pt2)) if i == 1 else (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2))

def projected(mk, d, dot, ab, Pvec):                   # -a g + b P P on the two photon vertices
    return -ab[0] * trace(mk(M, M), d, dot) + ab[1] * trace(mk(Pvec, Pvec), d, dot)

def real(z, u, eps, i, parts='abc', x=None):
    """Cut numerator x propagators (spin density p/2) at y = 1 - u (gluon plus fraction), Q = 1.
    x given: the hadronic projector, P = p/xi with xi = x/z."""
    d = 4 - 2 * eps; y = 1 - u; s = (1 - z) / z
    pp, pm, qp, qm = Fr(1), Fr(0), -z, 1 / (2 * z)      # p = (1,0), q = (-z, 1/2z)
    lp = y * (1 - z); t = y * u * s; lm = t / (2 * lp)
    gram = {('p', 'p'): Fr(0), ('p', 'q'): qm, ('q', 'q'): Fr(-1), ('l', 'p'): lm, ('l', 'q'): lp * qm + lm * qp, ('l', 'l'): Fr(0)}
    dot = mkdot(gram); p, l = V(p=1), V(l=1); K = V(p=1, q=1); kp = V(p=1, q=1, l=-1); S = V(p=1, l=-1)
    S2 = -2 * lm; K2 = s
    assert dot(K[1], K[1]) == K2 and dot(kp[1], kp[1]) == 0 and dot(S[1], S[1]) == S2
    xi = Fr(1) if x is None else x / z
    ab = split(d, Fr(0), qm / xi, Fr(1), i); Pv = V(p=1 / xi)
    r = Fr(0)                                           # gluon polarization sum: -g
    if 'a' in parts: r -= projected(lambda m, n: [kp, m, S, A, p, A, S, n], d, dot, ab, Pv) / S2 ** 2
    if 'b' in parts: r -= 2 * projected(lambda m, n: [kp, A, K, m, p, A, S, n], d, dot, ab, Pv) / (K2 * S2)
    if 'c' in parts: r -= projected(lambda m, n: [kp, A, K, m, p, n, K, A], d, dot, ab, Pv) / K2 ** 2
    return r / 2

def fusion(z, u, eps, i):
    """gamma* g -> q qbar: closed quark trace, gluon density -g/(d-2) (the n nbar terms of [G.37.E15] drop out by the Ward identity)."""
    d = 4 - 2 * eps; y = 1 - u; s = (1 - z) / z; qp, qm = -z, 1 / (2 * z)
    lp = y * (1 - z); lm = y * u * s / (2 * lp)          # l = quark, K - l = antiquark
    dot = mkdot({('p', 'p'): Fr(0), ('p', 'q'): qm, ('q', 'q'): Fr(-1), ('l', 'p'): lm, ('l', 'q'): lp * qm + lm * qp, ('l', 'l'): Fr(0)})
    k1, k2, s1, s2 = V(l=1), V(p=1, q=1, l=-1), V(l=1, q=-1), V(l=1, p=-1)
    D = {0: dot(s1[1], s1[1]), 1: dot(s2[1], s2[1])}; ab = split(d, Fr(0), qm, Fr(1), i); r = Fr(0)
    L = {0: lambda m: [m, s1, A], 1: lambda m: [A, s2, m]}; R = {0: lambda n: [A, s1, n], 1: lambda n: [n, s2, A]}
    for a in (0, 1):
        for b in (0, 1): r -= projected(lambda m, n: [k1] + L[a](m) + [k2] + R[b](n), d, dot, ab, V(p=1)) / (D[a] * D[b])
    return r / (d - 2)

def fit(f, n, extra=1, start=2):                       # exact polynomial through n points, checked at one more
    xs = [Fr(1, start + k) for k in range(n)]; ys = [f(x) for x in xs]; c = [Fr(0)] * n
    for i in range(n):
        q = [Fr(1)]; den = Fr(1)
        for j in range(n):
            if j != i:
                q = [(q[k - 1] if k else 0) - xs[j] * (q[k] if k < len(q) else 0) for k in range(len(q) + 1)]; den *= xs[i] - xs[j]
        for k in range(n): c[k] += ys[i] * q[k] / den
    for k in range(extra):
        x = Fr(3, 7 + 4 * k); assert f(x) == sum(ck * x ** m for m, ck in enumerate(c)), 'fit fails'
    return c

def born(eps, i):                                      # oneParticleCut at z = 1
    d = 4 - 2 * eps; dot = mkdot({('p', 'p'): Fr(0), ('p', 'q'): Fr(1, 2), ('q', 'q'): Fr(-1)}); p, K = V(p=1), V(p=1, q=1)
    return projected(lambda m, n: [K, m, p, n], d, dot, split(d, Fr(0), Fr(1, 2), Fr(1), i), p) / 2   # times 2 pi / 4 pi

def measure(eps, mu): return mu ** (2 * eps) * (2 * PI) ** (-(4 - 2 * eps)) * (4 * PI) ** 2 / (4 * PI)

@functools.lru_cache(None)
def real_profile(eps, i, mu, parts='abc'):
    """R(z) = c ((1-z)/z)^(-eps) r(z)/(z^a (1-z)); returns c, [r_k], a."""
    def ry(z):                                         # y integral, exact in z only after the Beta functions: keep coefficients in u
        if parts == 'g': return fit(lambda u: (u * (1 - u)) ** 2 * fusion(z, u, eps, i), 7)
        return fit(lambda u: u ** 2 * real(z, u, eps, i, parts), 5)
    fe = float(eps); om = 2 * PI ** (1 - fe) / G(1 - fe)
    c = measure(fe, mu) * 2 * PI ** 2 * om / 2; tot = None
    q = 2 if parts == 'g' else 0
    for m in range(7 if q else 5):                      # coefficient of u^(m-2) y^(-q), as a function of z
        cz = fit(lambda z: (1 - z) * z * ry(z)[m], 7)
        if m == 0 and not q: assert all(v == 0 for v in cz); continue
        b = B(1 - fe - q, m - 1 - fe); w = [float(v) * b for v in cz]
        tot = w if tot is None else [p + q for p, q in zip(tot, w)]
    return c, tot, 1

def Rval(prof, eps, z, w=0): c, r, a = prof; return c * ((1 - z) / z) ** (-eps) / (z ** (a + w) * (1 - z)) * sum(v * z ** k for k, v in enumerate(r))
def Rint(prof, eps, w=0):                              # endpointDR over (0,1)
    c, r, a = prof; return c * sum(v * B(k - a - w + 1 + eps, -eps) for k, v in enumerate(r) if abs(v) > 1e-13)

@functools.lru_cache(None)
def vertex(eps, i, mu):
    """Vertex + conjugate at z = 1: residue of l^- at (p-l)^2 = 0 for 0 < X < 1; the 1/t and constant parts in t = l_T^2 are scaleless."""
    d = 4 - 2 * eps; ab = split(d, Fr(0), Fr(1, 2), Fr(1), i); p = V(p=1)
    def N(X, t, lm=None):
        lm = -t / (2 * (1 - X)) if lm is None else lm
        gram = {('p', 'p'): Fr(0), ('p', 'q'): Fr(1, 2), ('q', 'q'): Fr(-1), ('l', 'p'): lm, ('l', 'q'): X / 2 - lm, ('l', 'l'): 2 * X * lm - t}
        dot = mkdot(gram); K, k1, k2 = V(p=1, q=1), V(p=1, q=1, l=-1), V(p=1, l=-1)
        return projected(lambda m, n: [K, A, k1, m, k2, A, p, n], d, dot, ab, p) / 2
    X, t = Fr(1, 3), Fr(2, 5); v = [N(X, t, Fr(j)) for j in range(4)]
    assert v[2] - 2 * v[1] + v[0] == 0 and v[3] - 2 * v[2] + v[1] == 0       # degree <= 1 in l^-: absolutely convergent, no arc
    h = fit(lambda X: N(X, -X * (1 - X)), 5); fe = float(eps)
    I = sum(-float(c) * B(k - fe, 1 - fe) for k, c in enumerate(h) if c != 0)
    return (4 * PI) ** 2 * mu ** (2 * fe) * (2 * PI) ** (-(4 - 2 * fe)) * 2 * (-PI) * PI ** (1 - fe) * G(fe) * I / 2     # 1/2 = 2pi/4pi

def quad(f, a, b, n=400):                              # tanh-sinh
    s = 0.0; hh = 7.0 / n
    for k in range(-n, n + 1):
        t = k * hh / 2 * 1.0; q = math.exp(-PI * math.sinh(t)); one = q / (1 + q)       # 1 - node
        w = PI * math.cosh(t) * q / (1 + q) ** 2 * hh / 2
        if one <= 1e-15 or 1 - one <= 0: continue
        s += w * f(b - (b - a) * one)
    return (b - a) * s

def conv(delta, plus, reg, f, x):                      # [R.8]
    return delta * f(x) + quad(lambda z: plus(z) * (f(x / z) / z - f(x)), x, 1) - f(x) * quad(plus, 0, x) + quad(lambda z: reg(z) * f(x / z) / z, x, 1)

S = lambda e: (4 * PI) ** e / G(1 - e)
Pplus = lambda z: 2 * (1 + z * z) / (1 - z)            # P_qq = [Pplus]_+ in a_s units, over C_F
B0 = {1: 0.5, 2: 1.0}

def pairing(eps, i, mur, muf, f, x, w, bare=False):
    """coeffEpsPairing 1 at Q = 1: DIS - C0 (f_ren).  w = 1: profile divided by i.weight z, as [G.37.E33] since B120 item 1 (A); w = 0: before.
    bare: operator with bare quark fields, as [H2.d3] and [G.38.E8] since B120 item 2 (A).
    Counterterms: 2 d1 - d2 (cut line) - d2 (treeResidue) = 0 with d1 = d2.  f_ren = rho^(-2eps) Z1 - d2 = -S P/eps (pinned by finiteness)."""
    fe = float(eps); pr = real_profile(eps, i, mur); w = w if i == 2 else 0
    D = Rint(pr, fe, w) + vertex(eps, i, mur); R = lambda z: Rval(pr, fe, z, w)
    dis = conv(D, R, lambda z: 0.0, f, x)
    d2 = -S(fe) / fe                                   # Feynman gauge
    Z = (muf / mur) ** (-2 * fe) * -S(fe) / fe         # times the kernel P + 1 delta (self-energy part removed)
    pdf = Z * (conv(0, Pplus, lambda z: 0.0, f, x) + f(x)) - d2 * f(x)
    if bare: pdf = Z * conv(0, Pplus, lambda z: 0.0, f, x)     # + d2 on the bare PDF: f_ren = rho^(-2eps) Z1, Z1 = -S P/eps
    return dis, B0[i] * pdf

def textbook(i, muf, f, x):
    """Collins (9.54), F2 divided by z; F_L from (9.47); F1 = (C2 - CL)/2; scale log P ln(Q^2/muf^2)."""
    L = math.log(1 / muf ** 2)
    pl = lambda z: (4 * math.log(1 - z) - 3) / (1 - z) + L * Pplus(z)
    rg = lambda z: -2 * (1 + z) * math.log(1 - z) - 2 * (1 + z * z) / (1 - z) * math.log(z) + 6 + 4 * z - (4 * z if i == 1 else 0)
    return B0[i] * conv(-9 - 2 * PI ** 2 / 3, pl, rg, f, x)

Pqg = lambda z: 2 * (z * z + (1 - z) ** 2)             # P_qg / T_F in a_s units

def pairing_gluon(eps, i, mur, muf, f, x):
    """Gluon target, coefficient of T_F e_f^2 a_s: fusion minus C0 x (quark and antiquark in gluon, f_ren = rho^(-2eps) Z1)."""
    fe = float(eps); pr = real_profile(eps, i, mur, 'g'); Z = (muf / mur) ** (-2 * fe) * -S(fe) / fe
    return conv(0, lambda z: 0.0, lambda z: Rval(pr, fe, z, 1 if i == 2 else 0) - B0[i] * 2 * Z * Pqg(z), f, x)

def textbook_gluon(i, muf, f, x):
    """Collins (9.43)/(9.45): F2g/z = 4 T_F a_s {(1 - 2z + 2z^2) ln[Q^2 (1-z)/(mu^2 z)] - 1 + 8z(1-z)}; C_L = 16 T_F z(1-z)."""
    L = math.log(1 / muf ** 2)
    c2 = lambda z: 4 * ((1 - 2 * z + 2 * z * z) * (math.log((1 - z) / z) + L) - 1 + 8 * z * (1 - z))
    return conv(0, lambda z: 0.0, lambda z: c2(z) if i == 2 else (c2(z) - 16 * z * (1 - z)) / 2, f, x)

def limit(g, hs=(Fr(1, 50), Fr(1, 30), Fr(1, 20), Fr(1, 15))):  # even part, polynomial extrapolation in eps^2
    pts = [(float(h) ** 2, (g(h) + g(-h)) / 2) for h in hs]; r = 0
    for a, (xa, ya) in enumerate(pts):
        l = 1.0
        for b, (xb, _) in enumerate(pts):
            if b != a: l *= -xb / (xa - xb)
        r += l * ya
    return r

def main():
    f = lambda y: y ** 0.7 * (1 - y) ** 3 if y < 1 else 0.0
    x = 0.3; ok = True
    def rep(name, a, b, tol):
        nonlocal ok; good = abs(a - b) <= tol * max(1, abs(b)); ok &= good; print(f'  {"ok  " if good else "FAIL"} {name}: {a:.9g}  vs {b:.9g}')
    print('1. Born endpoint: 2pi/(4pi) x numerator (expected 1/2, 1)')
    for i in (1, 2): rep(f'F{i}', float(born(Fr(1, 9), i)) / 2, B0[i], 0)
    print('2. Region kernel (hadronic projector, xi = x/z) / partonic value, exact: expected 1 (F1), xi (F2)')
    for i in (1, 2):
        for parts in 'abc':
            for z, u, e in ((Fr(2, 5), Fr(1, 3), Fr(1, 11)), (Fr(4, 7), Fr(3, 5), Fr(-1, 7))):
                xx = Fr(1, 5); a, b = real(z, u, e, i, parts, xx), real(z, u, e, i, parts)
                want = xx / z if i == 2 else 1
                good = a == want * b; ok &= good; print(f'  {"ok  " if good else "FAIL"} F{i} graph ({parts}) z={z}: ratio {a / b if b else "0/0"}')
    print('3. Pole of the pairing [A.1e] (eps x pairing at small eps; 0 if the limit exists)')
    for i, w in ((1, 0), (2, 0), (2, 1)):
        v = []
        for e in (Fr(1, 400), Fr(1, 800)): a, b = pairing(e, i, 1.0, 1.0, f, x, w); v.append(float(e) * (a - b))
        print(f'  F{i} {"profile / weight" if w or i == 1 else "old definition"}: {v[0]:+.6f} {v[1]:+.6f}')
        if i == 2 and w == 0: rep('F2 residue = C0 x [P(1-z)] pairing', 2 * v[1] - v[0], quad(lambda z: Pplus(z) * (1 - z) * f(x / z) / z, x, 1), 1e-3)
    print('4. Limit of the pairing against the textbook coefficient (Q = 1)')
    for mur, muf in ((1.0, 1.0), (1.3, 1.3), (1.3, 0.7)):
        for i in (1, 2):
            g = lambda e: (lambda t: t[0] - t[1])(pairing(e, i, mur, muf, f, x, 1))
            extra = 2 * math.log(mur / muf) * B0[i] * f(x)       # field renormalization at mu_r, Z1 at mu_f (B120 item 2)
            tag = f'F{i}{"" if i == 1 else " (profile / z)"} mu_r={mur} mu_f={muf}'
            v = limit(g); rep(tag + ', old operator: textbook + B ln(mu_r^2/mu_f^2) delta', v, textbook(i, muf, f, x) + extra, 1e-7)
            g2 = lambda e: (lambda t: t[0] - t[1])(pairing(e, i, mur, muf, f, x, 1, True))
            rep(tag + ', definitions as changed: textbook', limit(g2), textbook(i, muf, f, x), 1e-7)
    print('5. Gluon channel, coeff only (region side 0 by scope), definitions as changed')
    for mur, muf in ((1.0, 1.0), (1.3, 0.7)):
        for i in (1, 2): rep(f'F{i} gluon mu_r={mur} mu_f={muf}', limit(lambda e: pairing_gluon(e, i, mur, muf, f, x)), textbook_gluon(i, muf, f, x), 1e-7)
    print('ALL OK' if ok else 'SOME CHECKS FAIL')
main()
