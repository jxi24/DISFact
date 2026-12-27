#!/usr/bin/env python3
"""[P4.h13.reg.c] T_{T,x} Gamma of the two interference cuts against Born x pdfGraphValue of a one-gluon PDF graph.

Both sides are built from the half-edge data of the graphs (realG, chainWilsonGraph f true and its mirror) and the evaluator rules
([GE.E22]-[GE.E26e], [GE.E29], [GE.E32], [N.W1], [N.W2]): i factors, signs, g_s = 4 pi, colour, 1/(nV! nH!), (2 pi) powers, cut factors.
The rules are transliterated by hand; this does not run Lean. Common to both sides and left out: target amplitude, coupling factor
(mu^eps)^2, the measure in (k^-, k_T) and the normalisation of the continued l_T integral.

PASS CRITERION, fixed before the first run:
 A  colour: the 3 x 3 matrix between the target legs is the same on both sides and is C_F * 1, to 1e-12.
 B  integrand, random points, explicit gamma matrices in D = 4, 6, 8, any target matrix:
    (pi/q^-) DIS / (weight(x) e_f^2 (1/2 | 1) PDF) = [K^2/(K^2 -+ i eta)] [(l^+ -+ i eta)/l^+] to 1e-10 (upper sign outerLeftG).
 C  l_T formula against direct quadrature at eps = +0.3, to 1e-6.
 D  values at fixed (k^-, k_T), eps = -0.3, -0.45: DIS(eta) and PDF(eta), each over the common value at eta = 0, differ from 1 by
    less than 1e-2 at eta = 1e-10, with rate eta^(-eps) to 0.02 between 1e-8 and 1e-10; doubling the nodes changes nothing above 1e-8.
"""
import sys, math, itertools
import numpy as np
PI = math.pi; FAIL = []
def check(ok, msg):
    if not ok: FAIL.append(msg); print('   FAILED:', msg)

# ---------- graphs: half-edges as in Lean
VTX = [0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
FD = ['q', 'Q', 'q', 'Q', 'q', 'Q', 'q', 'Q', 'g', 'q', 'Q', 'g']
FP = ['q', 'Q', 'Q', 'e', 'q', 'e', 'e', 'e', 'g', 'Q', 'q', 'g']
KD = ['T', 'J', 'J', 'qqg', 'qqg']; KP = ['T', 'op', 'op', 'eik', 'qqg']
DIS = {'outerLeftG': dict(pair=[7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8], side=[1, 1, 0, 1, 0], field=FD, kind=KD),
       'outerRightG': dict(pair=[3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8], side=[1, 1, 0, 0, 1], field=FD, kind=KD)}
PDF = {'outerLeftG': dict(pair=[9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8], side=[1, 1, 0, 0, 1], field=FP, kind=KP),
       'outerRightG': dict(pair=[2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8], side=[1, 1, 0, 1, 0], field=FP, kind=KP)}
def well_formed(g):
    p, f = g['pair'], g['field']; dual = {'q': 'Q', 'Q': 'q', 'g': 'g', 'e': 'e'}
    return all(p[p[h]] == h and p[h] != h and f[p[h]] == dual[f[h]] for h in range(12))
def at(g, v, fld): return [h for h in range(12) if VTX[h] == v and g['field'][h] == fld]
def chain(g, h):                                                        # walkQuark: outgoing quark half-edges along the flow
    out = [h]
    while True:
        v = VTX[g['pair'][out[-1]]]; n = at(g, v, 'q')
        if g['kind'][v] in ('T', 'op') or not n: return out
        out.append(n[0])
def cut(g, h): return g['side'][VTX[h]] != g['side'][VTX[g['pair'][h]]]
def momenta(g, k, q, l):
    """momentum out of the vertex at each half-edge: conservation, k at half-edge 0, q into J (kind J, left), out of J on the right,
    l on the cut gluon from left to right; for a PDF graph the operators absorb what the quark brings into the Wilson line"""
    n = 12; A, b = [], []
    def row(c, r): A.append(c); b.append(r)
    for h in range(n):
        if h < g['pair'][h]: c = np.zeros(n); c[h] = c[g['pair'][h]] = 1; row(c, 0 * k)
    for v in range(5):
        c = np.array([1. if VTX[h] == v else 0. for h in range(n)]); s = 0 * k
        if g['kind'][v] == 'J': s = q if g['side'][v] else -q
        row(c, s)
    gl = [h for h in range(n) if g['field'][h] == 'g' and g['side'][VTX[h]]][0]
    c = np.zeros(n); c[0] = 1; row(c, k); c = np.zeros(n); c[gl] = 1; row(c, l)
    X, res, rk, _ = np.linalg.lstsq(np.array(A), np.array(b), rcond=None); assert rk == n
    assert np.allclose(np.array(A) @ X, np.array(b)); return X

# ---------- gamma matrices, light-front components (+, -, perp...), a.b = a+b- + a-b+ - perp
def gammas(D):
    s = [np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]; one = np.eye(2); n = D // 2; E = []
    for i in range(n):
        for a in (0, 1):
            m = np.eye(1)
            for j in range(n): m = np.kron(m, s[2] if j < i else s[a] if j == i else one)
            E.append(m)
    return [E[0]] + [1j * e for e in E[1:]]
class Dirac:
    def __init__(s, D):
        g = gammas(D); s.D = D; s.N = g[0].shape[0]; r = math.sqrt(.5); s.p, s.m = r * (g[0] + g[1]), r * (g[0] - g[1]); s.t = g[2:]; s.g = g
    def sl(s, v): return v[0] * s.m + v[1] * s.p - sum(a * b for a, b in zip(v[2:], s.t))   # v+ gamma^- + v- gamma^+ - v_T.gamma_T
    def tr(s, m): return np.trace(m) * 4 / s.N
def dot(a, b): return a[0] * b[1] + a[1] * b[0] - a[2:] @ b[2:]
def sc(left, c): return c if left else np.conj(c)
def fden(left, p2, eta): return p2 + (1j if left else -1j) * eta

# ---------- colour [GE.E25], [GE.E9e]
def gellmann():
    T = np.zeros((8, 3, 3), complex); i = 0
    for (a, b) in ((0, 1), (0, 2), (1, 2)):
        T[i][a, b] = T[i][b, a] = .5; T[i + 1][a, b], T[i + 1][b, a] = -.5j, .5j; i += 2
    T[6] = np.diag([.5, -.5, 0]); T[7] = np.diag([1, 1, -2]) / (2 * math.sqrt(3)); return T
def eik_chain(g, e):
    out = [e]
    while not cut(g, out[-1]):
        w = VTX[g['pair'][out[-1]]]
        if g['kind'][w] != 'eik': break
        a, b = at(g, w, 'e'); out.append(b if a == g['pair'][out[-1]] else a)
    return out
def eik_near(g, h): return any(g['kind'][v] == 'op' and h in eik_chain(g, at(g, v, 'e')[0]) for v in range(5))
def colour(g):
    """matrix [colour of the target leg 1, colour of the target leg 0]"""
    T = gellmann(); rep = [min(h, g['pair'][h]) for h in range(12)]; ops = []
    for v in range(5):
        if g['kind'][v] in ('J', 'op'):
            hs = [h for h in range(12) if VTX[h] == v]; ops += [np.eye(3), [rep[h] for h in hs]]
        elif g['kind'][v] == 'qqg': ops += [T, [rep[at(g, v, 'g')[0]], rep[at(g, v, 'q')[0]], rep[at(g, v, 'Q')[0]]]]
        elif g['kind'][v] == 'eik':
            e1, e2 = at(g, v, 'e'); inf, op = (e1, e2) if eik_near(g, e1) else (e2, e1)
            to_op = any(g['kind'][w] == 'op' and at(g, w, 'q') and inf in eik_chain(g, at(g, w, 'e')[0]) for w in range(5))
            o, i = (op, inf) if to_op else (inf, op); ops += [T, [rep[at(g, v, 'g')[0]], rep[o], rep[i]]]
    return np.einsum(*ops, [rep[1], rep[0]])

# ---------- DIS side: T_{T,x} Gamma = one pair projection around {T, x}
def split(d, i, P, q, Q):
    Pq = dot(P, q); Pt = dot(P, P) + Pq ** 2 / Q ** 2
    return (1 / (d - 2), 1 / ((d - 2) * Pt)) if i == 1 else (Pq / ((d - 2) * Pt), Pq * (d - 1) / ((d - 2) * Pt ** 2))
def proj(v): r = 0 * v; r[0] = v[0]; return r
def dis(g, G, i, Q, P, q, k, l, eta, ef):
    """pre-integrand [GE.E26e] without colour and target; matrix [row at leg 1, column at leg 0]"""
    D = G.D; full = momenta(g, k, 0 * k, l); full[:] = momenta(g, k, q, l); hard = momenta(g, proj(k), q, proj(l)); A = (0, 3)
    n = np.zeros(D); n[1] = 1; nb = np.zeros(D); nb[0] = 1; hs = chain(g, 0); p = g['pair']
    gh = [h for h in range(12) if g['field'][h] == 'g' and VTX[h] == 4][0]                       # K mark at the hard end
    c = -1 / dot(n, hard[gh]); assert cut(g, gh)
    def line(h):
        inA = VTX[h] in A or VTX[p[h]] in A; m = full if inA else hard; left = bool(g['side'][VTX[h]])
        if 0 in (VTX[h], VTX[p[h]]): return np.eye(G.N)
        if cut(g, h): return G.sl(m[h] if left else m[p[h]])
        return sc(left, 1j) / fden(left, dot(m[h], m[h]), eta) * G.sl(m[h])
    def vert(v, ph):
        left = bool(g['side'][v])
        if g['kind'][v] == 'J': return sc(left, 1j * ef) * ph
        return sc(left, 1j * 4 * PI) * (G.sl(n) if v == 3 else G.sl(hard[gh]))
    a, b = split(D, i, P, q, Q); hv = [j for j in range(1, len(hs)) if VTX[hs[j]] != 3]; lo, hi = hv[0], hv[-1]
    def word(js, ph):                                                   # rows at the end of the flow; js: list of ('L'|'V', index)
        m = np.eye(G.N)
        for t, j in js: m = (line(hs[j]) if t == 'L' else vert(VTX[hs[j]], ph)) @ m
        return m
    H = [x for j in range(lo, hi + 1) for x in (('V', j), ('L', j))][:-1]
    first = [x for j in range(0, lo) for x in (('V', j), ('L', j))][1:]; last = [('L', hi)] + [x for j in range(hi + 1, len(hs)) for x in (('V', j), ('L', j))]
    met = sum((1 if m == 0 else -1) * G.tr(word(H, G.g[m]) @ G.sl(nb)) for m in range(D)) / 2; mom = G.tr(word(H, G.sl(P)) @ G.sl(nb)) / 2
    outer = word(last, None) @ (G.sl(n) / 2) @ word(first, None)
    return c * (-a * met + b * mom) * outer / (math.factorial(5) * math.factorial(12) * 4 * PI)

# ---------- PDF side [GE.E26a], [GE.E32]
def pdf(g, G, k, l, eta):
    m = momenta(g, k, 0 * k, l); p = g['pair']; n = np.zeros(G.D); n[1] = 1
    def line(h):
        left = bool(g['side'][VTX[h]])
        if 0 in (VTX[h], VTX[p[h]]): return np.eye(G.N)
        assert not cut(g, h); return sc(left, 1j) / fden(left, dot(m[h], m[h]), eta) * G.sl(m[h])
    def piece(h0):
        hs = chain(g, h0); w = line(hs[0])
        for h in hs[1:]: w = line(h) @ (sc(bool(g['side'][VTX[h]]), 1j * 4 * PI) * G.sl(n)) @ w                # label end -> n slash
        return w, VTX[p[hs[-1]]]
    w1, v1 = piece(0); v2 = [v for v in range(5) if g['kind'][v] == 'op' and v != v1][0]; w2, vt = piece(at(g, v2, 'q')[0]); assert vt == 0
    c = -1.0                                                            # cut gluon: -g
    for v in range(5):
        if g['kind'][v] == 'eik': c = c * sc(bool(g['side'][v]), 1j * 4 * PI)
    for h in range(12):
        if g['field'][h] == 'e' and h < p[h] and not cut(g, h):
            left = bool(g['side'][VTX[h]]); near = h if eik_near(g, h) else p[h]; s = 0.
            for e in eik_chain(g, near):
                w = VTX[p[e]]
                if not cut(g, e) and g['kind'][w] == 'eik': hg = at(g, w, 'g')[0]; s += m[hg if g['side'][VTX[hg]] else p[hg]][0]
            c = c * sc(left, 1j) / fden(left, s, eta)
    return c * w2 @ (G.sl(n) / 2) @ w1 / (math.factorial(5) * math.factorial(12))

x, Pp, EF = 0.3, 1.3, -1 / 3
def weight(i): return (1.0 if i == 1 else x) * EF ** 2 * (0.5 if i == 1 else 1.0)
def kin(D, Q, rng, on=True):
    qm = Q * Q / (2 * x * Pp); P = np.zeros(D); P[0] = Pp; q = np.zeros(D); q[0], q[1] = -x * Pp, qm
    lp = rng.uniform(.05, .9); k = np.zeros(D); k[0] = x * Pp + lp; k[1] = -rng.uniform(.1, 2); k[2:4] = rng.normal(size=2)
    l = np.zeros(D); l[0] = lp; l[2:] = rng.normal(size=D - 2); l[1] = l[2:] @ l[2:] / (2 * lp); return qm, P, q, k, l

def part_ab():
    for n in DIS:
        a, b = colour(DIS[n]), colour(PDF[n]); dev = max(abs(a - b).max(), abs(a - 4 / 3 * np.eye(3)).max())
        print(f'A {n}: colour DIS[0,0] = {a[0, 0].real:.12f}, PDF[0,0] = {b[0, 0].real:.12f}, max deviation from C_F * 1: {dev:.1e}'); check(dev < 1e-12, 'colour ' + n)
        check(well_formed(DIS[n]) and well_formed(PDF[n]), 'graph data ' + n)
        for g in (DIS[n], PDF[n]): check(sum(h < g['pair'][h] for h in range(12)) - 5 + 1 == 2, 'two loops')
    rng = np.random.default_rng(3)
    for n, s in (('outerLeftG', 1), ('outerRightG', -1)):
        for i in (1, 2):
            w = 0; ex = None
            for D in (4, 6, 8):
                G = Dirac(D)
                for _ in range(40):
                    Q = rng.uniform(1, 6); eta = 10 ** rng.uniform(-3, 0); qm, P, q, k, l = kin(D, Q, rng)
                    L = PI / qm * dis(DIS[n], G, i, Q, P, q, k, l, eta, EF); R = weight(i) * pdf(PDF[n], G, k, l, eta)
                    K2 = 2 * l[0] * qm; f = K2 / (K2 - 1j * s * eta) * (l[0] - 1j * s * eta) / l[0]
                    w = max(w, abs(L - f * R).max() / abs(f * R).max()); ex = np.vdot(R, L) / np.vdot(R, R) / f
            print(f'B {n} F{i}: max |DIS/(f Born PDF) - 1| = {w:.1e} (120 points, D = 4, 6, 8); last ratio {ex.real:+.12f} {ex.imag:+.1e}i'); check(w < 1e-10, f'integrand {n} F{i}')

# ---------- values at fixed (k^-, k_T)
def lT_integral(eps, z, k2, s, eta):                                    # int d^(2-2eps) l_T 1/(S^2 + i s eta), l on shell
    omz = 1 - z; return -omz * PI ** (1 - eps) * math.gamma(eps) * (omz * (-z * k2 - 1j * s * eta) + 0j) ** (-eps)
def part_c():
    eps, z, km, kT = .3, .4, -.4, .3; kp = x * Pp / z; k2 = 2 * kp * km - kT ** 2; omz = 1 - z
    for s in (1, -1):
        eta = .05; t, h = np.linspace(-6, 6, 40001, retstep=True); r = np.exp(PI / 2 * np.sinh(t)); w = h * PI / 2 * np.cosh(t) * r
        # shift l_T by (1-z) k_T (convergent, dimension 1.4): S^2 = -(r^2/(1-z)) + z k^2
        v = (2 * PI ** (1 - eps) / math.gamma(1 - eps) * w * r ** (1 - 2 * eps) / (-r ** 2 / omz + z * k2 + 1j * s * eta)).sum()
        d = abs(v / lT_integral(eps, z, k2, s, eta) - 1); print(f'C l_T formula at eps = +0.3, sign {s:+d}: {d:.1e}'); check(d < 1e-6, 'l_T formula')
def value(which, s, eps, Q, km, kT, eta, n, T=5.0):
    """l^+ integral; common factors (2 pi powers, pi/l^+ of the cut gluon, C_F, -(4 pi)^2 / (5! 12!)) kept once and equal on both sides
    by A and B; the trace is n-slash S-slash n-slash = 2 S^+ n-slash with S^+ = x P^+"""
    t = np.linspace(-T, T, n); u = PI * np.sinh(t); a = 1 / (1 + np.exp(-u)); b = 1 / (1 + np.exp(u)); w = (t[1] - t[0]) * PI * np.cosh(t) * a * b
    L = (1 - x) * Pp; lp = L * a; w = w * L; kp = x * Pp + lp; z = x * Pp / kp; qm = Q * Q / (2 * x * Pp); omz = lp / kp; k2 = 2 * kp * km - kT ** 2
    I = -omz * PI ** (1 - eps) * math.gamma(eps) * (omz * (-z * k2 - 1j * s * eta) + 0j) ** (-eps)
    e = {'DIS': 2 * qm / (2 * lp * qm - 1j * s * eta), 'PDF': 1 / (lp - 1j * s * eta)}[which]; xi = kp / Pp
    return (w * PI / lp * I * e * xi ** .5 * np.clip(b * (1 - x), 0, 1) ** 3).sum()
def part_d():
    ETA = (1e-2, 1e-4, 1e-6, 1e-8, 1e-10)
    for eps in (-.3, -.45):
        for n, s in (('outerLeftG', 1), ('outerRightG', -1)):
            ref = value('PDF', s, eps, 2., -.4, .3, 0., 801); r2 = value('PDF', s, eps, 2., -.4, .3, 0., 1601); check(abs(ref / r2 - 1) < 1e-8, 'nodes')
            for wh in ('DIS', 'PDF'):
                v = [abs(value(wh, s, eps, 2., -.4, .3, e, 801) / ref - 1) for e in ETA]; nn = max(abs(value(wh, s, eps, 2., -.4, .3, e, 1601) / value(wh, s, eps, 2., -.4, .3, e, 801) - 1) for e in ETA)
                rate = math.log(v[-2] / v[-1]) / math.log(100)
                print(f'D {n} eps={eps} {wh}(eta)/limit - 1: ' + ' '.join(f'{u:.1e}' for u in v) + f'; rate eta^{rate:.3f}; nodes {nn:.0e}')
                check(v[-1] < 1e-2 and abs(rate + eps) < .02 and nn < 1e-8, f'value {n} {wh} {eps}')

if __name__ == '__main__':
    part_ab(); part_c(); part_d()
    print('all checks passed' if not FAIL else f'{len(FAIL)} checks FAILED'); sys.exit(bool(FAIL))
