#!/usr/bin/env python3
"""[P4.h13.reg.c] nested region terms of the real cuts (rung, both interference cuts), k = 2, quark flow.  numpy only, about 15 s.
Run: OMP_NUM_THREADS=2 python3 -I scripts/real_nested_regions.py        Notes: NOTES/study-p4k2-kernel.md, section 11
Transliterated by hand: approxTerm [RG.11.d8] (projection, K mark), addPair [RG.11.d7] (a nested term gains the pair of the
outer region if it shares no half-edge with the pairs it has, B137 (A): of all chains only T_{T} ... T_{T,x,y} of the rung), gluonTermsD [GE.E23a] on a cut
line, photonSplit [GE.E23b], hardMapBlob [GE.E29k], hardCut [GE.E14n], qCoeff [GE.7m].
0. Labellings: hard cut line, its loops after projection, photon momentum on the gluon, for every chain of regions.
1. Integrands with an arbitrary target matrix at finite eta: zero, or Born x PDF integrand x propagator ratio.
2. Integrals at finite eta: {T,x} of the interference against the PDF side; the scaleless nested terms.
3. Exact graph - T_{T} - C_{top} at fixed (k^-, k_T) falls like Q^-(2 + 2 eps) (signs and sum of the terms).
Not run: Lean, colour (C_F divided out), labelling factors, complex eps, antiquarks.  Exits 1 if a check fails.
"""
import math, os, random, sys
from collections import Counter
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
def load(name, tail):
    src = open(os.path.join(here, name)).read().rstrip(); assert tail in src
    env = {'__file__': os.path.join(here, name), '__name__': 'loaded'}
    exec(compile(src[:src.rindex(tail)], name, 'exec'), env); return env
R94 = load('b94_item4_routing.py', '\nmain()')
PI, G = math.pi, math.gamma
FAIL = []
def check(ok, what):
    if not ok: FAIL.append(what); print('   FAILED:', what)

# ---------- 0. labellings
def q_coeff(g, side, S):                                                # [GE.7c'], [GE.7c5], [GE.7m]
    root = [v for v in range(g.nV) if g.kind[v] == 'J'][0]
    up = R94['bfs_from'](g, lambda h: g.vtx[h] not in S and g.vtx[g.pair[h]] not in S, [-1 if v == root else None for v in range(g.nV)])
    def path(u):
        out = [u]
        while up[u] not in (None, -1): u = g.vtx[g.pair[up[u]]]; out.append(u)
        return out
    src = lambda u: (1 if side[u] else -1) if g.kind[u] == 'J' else 0
    sub = lambda v: sum(src(u) for u in range(g.nV) if v in path(u))
    def c(h):
        if up[g.vtx[h]] == h: return sub(g.vtx[h])
        if up[g.vtx[g.pair[h]]] == g.pair[h]: return -sub(g.vtx[g.pair[h]])
        return 0
    return [c(h) for h in range(g.nH)]

def labellings(n):
    rng = random.Random(266); print(f'0. {n} random labellings of each forward graph, all chains of regions')
    import itertools
    for name in ('ladder xJJy', 'vertex xJyJ', 'vertex JxJy'):
        res = Counter()
        for _ in range(n):
            g = R94['DIS'][name].relabel(rng)
            for s in R94['cuts'](g, False):
                if R94['excluded'](g, s): continue
                ch, L = R94['routing'](g, s, 'new'); reps, h = R94['hard_cut'](g, s, ch, L)
                if len(reps) != 2: continue
                regs = [frozenset(a) for a in R94['regions'](g, s)]; q = q_coeff(g, s, frozenset().union(*regs))
                gl = [e for e in reps if g.f[e] == 'g'][0]
                kl = [j for j in range(g.loops) if any(L[e][j] for e in range(g.nH) if g.kind[g.vtx[e]] == 'T')]
                good = h is not None and g.f[h] != 'g' and len(kl) == 1 and L[gl][kl[0]] == 0 and q[gl] == 0
                for r in range(1, len(regs) + 1):
                    for c in itertools.permutations(regs, r):
                        if not all(a < b for a, b in zip(c, c[1:])): continue
                        lt = any(L[h][j] for j in range(g.loops) if j not in kl)
                        for a in c:
                            infl = {j for j in range(g.loops) if any(L[e][j] for e in range(g.nH) if g.vtx[e] not in a and g.vtx[g.pair[e]] in a)}
                            if len(a) > 1: lt = lt and not (infl >= set(range(g.loops)) and g.vtx[h] not in a and g.vtx[g.pair[h]] not in a)
                        nm = ' '.join('T{' + ','.join('T' if g.kind[v] == 'T' else f'v{g.vname[v]}' for v in sorted(a, key=lambda v: g.vname[v])) + '}' for a in c)
                        res[nm, 'ok' if good else 'BAD', 'l_T in hard cut' if lt else 'no l_T'] += 1
        print('  ', name)
        for (nm, ok, lt), k in sorted(res.items()):
            print(f'      {nm:34s} {ok} {lt} ({k})'); check(ok == 'ok' and (lt == 'no l_T') == (nm != 'T{T}'), f'{name} {nm}')

# ---------- traces
def V(**c): return ('v', c)
def tr(word, d, dot):
    pairs = [(j - i, i, j) for i, a in enumerate(word) if a[0] == 'i' for j in range(i + 1, len(word)) if word[j] == a]
    if pairs:
        _, i, j = min(pairs)
        if j == i + 1: return d * tr(word[:i] + word[j + 1:], d, dot)
        b = word[i + 1]; t = word[:i] + word[i + 2:]
        return 2 * tr(t[:j - 2] + [b] + t[j - 1:], d, dot) - tr(word[:i] + [b, word[i]] + word[i + 2:], d, dot)
    if not word: return 4.0
    if len(word) % 2: return 0.0
    return sum((-1.0) ** (j - 1) * dot(word[0][1], word[j][1]) * tr(word[1:j] + word[j + 1:], d, dot) for j in range(1, len(word)))
def dotter(vec, memo=None):                                                        # name -> (plus, minus, t1, t2, t3)
    def d2(i, j): u, v = vec[i], vec[j]; return u[0] * v[1] + u[1] * v[0] - u[2] * v[2] - u[3] * v[3] - u[4] * v[4]
    memo = {} if memo is None else memo
    def dot(a, b):
        s = 0.0
        for i, ci in a.items():
            for j, cj in b.items():
                if (i, j) not in memo: memo[i, j] = memo[j, i] = d2(i, j)
                s = s + ci * cj * memo[i, j]
        return s
    return dot
A, M = ('i', 'a'), ('i', 'm')
x, Pp = 0.3, 1.7
W = {1: 1.0, 2: x}
BORN = {1: 0.5, 2: 1.0}
def split(d, i, Q, qm):
    Pq = Pp * qm; Pt2 = Pq ** 2 / Q ** 2
    return (1 / (d - 2), 1 / ((d - 2) * Pt2)) if i == 1 else (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2))

def two_pairs(chain):
    """addPair with sharesEnd: pairs from the innermost operator outwards; half-edges ('T', side) target legs, ('S', side) lines of x, y"""
    ps = []
    for a in reversed(chain):
        p = ('S' if 'x' in a else 'T', 'L'), ('S' if 'y' in a else 'T', 'R')
        if not any(set(p) & set(q) for q in ps): ps.append(p)
    return len(ps) == 2
GRAPHS = ('rung', 'int L', 'int R')                                     # int L: emission off the initial quark on the left of the cut
def term(g, chain, d, i, Q, k, l, eta, phi, w=None, K2=None, projected=None):
    """integrand of T_{A1} T_{A2} ... Gamma, chain = (A1 < A2 < ...), sets of 'x' (left end) and 'y' (right end); the target vertex is implicit.
    k, l: exact momenta; w = k^+ - x P^+ and K2 = (k + q)^2, given separately to avoid cancellations; phi: coefficients of the target matrix (a slash).  Without cut factors and density."""
    qm = Q * Q / (2 * x * Pp); zero = 0 * l[0]
    w = k[0] - x * Pp if w is None else w
    vec = {'n': (1., 0, 0, 0, 0), 'N': (0, 1., 0, 0, 0), 'kq': (w, k[1] + qm, k[2], k[3], k[4]), 'khq': (w, qm + zero, zero, zero, zero), 'P': (Pp, 0, 0, 0, 0), 'F': phi,
           'k': k, 'l': l, 'kh': (k[0], zero, zero, zero, zero), 'lh': (l[0], zero, zero, zero, zero)}
    dot = dotter(vec, None if K2 is None else {('kq', 'kq'): K2})
    def mom(ends, *cs):                                                 # momentum with the projections of the line with these end vertices
        kk = 'kh' if any(not (set(ends) & (a | {'T'})) for a in chain) else 'k'
        ll = 'lh' if any(a and not (set(ends) & (a | {'T'})) for a in chain) else 'l'
        return V(**{n: v for n, v in ((kk + ('q' if cs[1] else ''), cs[0]), (ll, cs[2])) if v})
    # left amplitude p' ... Phi, right amplitude Phi ... p'
    top = mom(({'rung': 'J', 'int L': 'J', 'int R': 'x'}[g], {'rung': 'K', 'int L': 'y', 'int R': 'K'}[g]), 1, 1, -1)
    S = lambda e: mom(e, 1, 0, -1)
    K = lambda e: mom(e, 1, 1, 0)
    gx, gy, c = A, A, -1.0                                              # cut gluon: -g, or -(slash at the hard end)(n at the other)/n.l
    marks = [a for a in chain if len(a) == 1]
    if marks:
        hard = 'y' if 'x' in marks[0] else 'x'
        sl = V(lh=1) if any(hard not in a for a in chain) else V(l=1)
        gx, gy = (V(N=1), sl) if hard == 'y' else (sl, V(N=1)); c = -1.0 / l[0]
    big = chain[-1] if chain else None
    den = 1.0
    def prop(v, left):
        nonlocal den
        den = den * (dot(v[1], v[1]) + (1j if left else -1j) * eta); return v
    if g in ('rung', 'int L'): sL = prop(S('xJ'), True)
    else: sL = prop(K('Jx'), True)
    if g in ('rung', 'int R'): sR = prop(S('Ky'), False)
    else: sR = prop(K('yK'), False)
    J, Jc = ('J',), ('Jc',)
    left = [J, sL, gx] if g != 'int R' else [gx, sL, J]
    right = [gy, sR, Jc] if g != 'int L' else [Jc, sR, gy]
    a, b = split(d, i, Q, qm)
    def photon(w): 
        f = lambda s, t: [s if z == J else t if z == Jc else z for z in w]
        return -a * tr(f(M, M), d, dot) + b * tr(f(V(P=1), V(P=1)), d, dot)
    PH = V(F=1)
    if big is None: return c * photon([top] + left + [PH] + right) / den
    nl = 2 if (g != 'int R' and 'x' in big) else 0                      # factors of the collinear part next to Phi
    nr = 2 if (g != 'int L' and 'y' in big) else 0
    HL, CL = left[:3 - nl], left[3 - nl:]; CR, HR = right[:nr], right[nr:]
    if projected if projected is not None else two_pairs(chain):         # also (slash n/2) tr[slash N Phi]/2 on the target legs
        PH = V(n=tr([V(N=1), PH], d, dot) / 4)
    col = tr([V(N=1)] + CL + [PH] + CR, d, dot) / 2
    return c * col * photon([top] + HL + [V(n=1)] + HR) / 2 / den

def pdf(g, d, k, l, phi):
    """PDF integrand at eta = 0: rung, or gluon between the quark and the Wilson line"""
    vec = {'N': (0, 1., 0, 0, 0), 'F': phi, 'k': k, 'l': l}; dot = dotter(vec); S = V(k=1, l=-1); S2 = dot(S[1], S[1])
    if g == 'rung': return -tr([V(N=1), S, A, V(F=1), A, S], d, dot) / 2 / S2 ** 2
    return -tr([V(N=1), S, V(N=1), V(F=1)], d, dot) / 2 / S2 / l[0]
def born(d, i, Q):                                                      # projected Born trace, (gamma^-/2) on the target lines
    qm = Q * Q / (2 * x * Pp); a, b = split(d, i, Q, qm)
    dot = dotter({'n': (1., 0, 0, 0, 0), 'p': (0, qm, 0, 0, 0), 'P': (Pp, 0, 0, 0, 0)})
    f = lambda m: tr([V(p=1), m, V(n=1), m], d, dot) / 2
    return -a * f(M) + b * f(V(P=1))
X, Y, XY, T0 = frozenset('x'), frozenset('y'), frozenset('xy'), frozenset()
TOP = {'rung': XY, 'int L': X, 'int R': Y}

def integrands():
    print('1. integrands, 200 random points, arbitrary target vector Phi, d = 4 - 2 eps with eps = -0.3, 0.2; max of |deviation| (relative)')
    rng = np.random.default_rng(1); n = 200; Q = 2.0; qm = Q * Q / (2 * x * Pp)
    k = np.array([x * Pp + rng.uniform(.05, 1, n), -rng.uniform(.1, 2, n), *rng.normal(size=(2, n)), np.zeros(n)])
    l = np.array([k[0] - x * Pp, np.zeros(n), *rng.normal(size=(3, n))]); l[1] = (l[2:] ** 2).sum(0) / (2 * l[0])
    phi = rng.normal(size=(5, n)); eta = 0.05
    for i in (1, 2):
        for eps in (-0.3, 0.2):
            d = 4 - 2 * eps; B = born(d, i, Q); worst = {}
            ref = abs(B * pdf('rung', d, k, l, phi))
            for ch in ((X,), (Y,), (X, XY), (Y, XY), (T0, X), (T0, Y), (T0, X, XY), (T0, Y, XY)):
                worst['rung ' + '<'.join('T' + ''.join(sorted(a)) for a in ch)] = np.max(abs(term('rung', ch, d, i, Q, k, l, eta, phi)) / ref)
            S2 = 2 * (k[0] - l[0]) * (k[1] - l[1]) - ((k[2:] - l[2:]) ** 2).sum(0); K2 = 2 * l[0] * qm
            for g in GRAPHS:
                s = {'rung': S2 ** 2 / (S2 ** 2 + eta ** 2), 'int L': S2 / (S2 + 1j * eta) * K2 / (K2 - 1j * eta), 'int R': S2 / (S2 - 1j * eta) * K2 / (K2 + 1j * eta)}[g]
                worst[f'{g} T{"".join(sorted(TOP[g]))} = Born x PDF'] = np.max(abs(term(g, (TOP[g],), d, i, Q, k, l, eta, phi) / (B * pdf(g, d, k, l, phi) * s) - 1))
                kh = np.array([k[0], 0 * k[0], 0 * k[0], 0 * k[0], 0 * k[0]]); Sh = -2 * k[0] * l[1]
                s = {'rung': Sh ** 2 / (Sh ** 2 + eta ** 2), 'int L': Sh / (Sh + 1j * eta) * K2 / (K2 - 1j * eta), 'int R': Sh / (Sh - 1j * eta) * K2 / (K2 + 1j * eta)}[g]
                # nested: rung line k_hat - l in the propagators only (the K part of the trace needs r^+ only)
                v = term(g, (T0, TOP[g]), d, i, Q, k, l, eta, phi)
                if g == 'rung':                                         # B137 (A): the target matrix is projected as well
                    hat = np.array([phi[0], *(0 * phi[1:])]); e = B * pdf(g, d, kh, l, hat) * s
                    worst['rung nested = Born x PDF(k_hat), projected target'] = np.max(abs(v / e - 1))
                    old = term(g, (T0, XY), d, i, Q, k, l, eta, phi, projected=False)
                    info = np.max(abs(old / e - 1)); worst['rung nested, before B137 (A) = Born x PDF(k_hat), full target'] = np.max(abs(old / (B * pdf(g, d, kh, l, phi) * s) - 1))
                else:
                    e = B * pdf(g, d, kh, l, phi) * s; worst[f'{g} nested = Born x PDF(k_hat)'] = np.max(abs(v / e - 1))
            print(f'   F{i} eps={eps}: ' + '; '.join(f'{a} {b:.0e}' for a, b in worst.items()) + f'; for information, |old/new nested rung - 1| up to {info:.1e}')
            for a, b in worst.items(): check(b < 1e-9, f'{a} F{i} eps={eps}: {b}')

# ---------- 2, 3: integrals
def de(n, T=3.6):
    s = np.linspace(-T, T, n); q = PI * np.sinh(s); a, b = 1 / (1 + np.exp(-q)), 1 / (1 + np.exp(q))
    return a, b, (s[1] - s[0]) * PI * np.cosh(s) * a * b
def dens(xi): y = np.clip(xi, 0, 1); return y ** 0.5 * (1 - y) ** 3
EP = -0.3
def top_value(g, eps, i, Q, km, kT, eta, nested=False, n=401):
    """C_top (or T_{T} T_top) at fixed (k^-, k_T): l_T by continuation, then l^+; common factor (pi/l^+)(pi/q^-) kept, 2 pi powers dropped"""
    d = 4 - 2 * eps; qm = Q * Q / (2 * x * Pp); a, _, w = de(n); lp = (1 - x) * Pp * a; w = w * (1 - x) * Pp; kp = x * Pp + lp
    omz = lp / kp; z = x * Pp / kp; k2 = 0.0 if nested else 2 * kp * km - kT ** 2; Dl = -omz * z * k2; K2 = 2 * lp * qm
    m = 0.0 if nested else km; t = 0.0 if nested else kT; o = np.ones_like(lp); phi = (Pp, 0, 0, 0, 0)
    base = PI ** (1 - eps); s = {'int L': 1, 'int R': -1, 'rung': 0}[g]; B = born(d, i, Q)
    if g != 'rung':                                                     # numerator / (S^2 + i s eta), S^2 = -((l_T - (1-z)k_T)^2 + Dl)/(1-z)
        N = -tr_w(kp - lp) / lp
        I = -omz * base * G(eps) * (Dl - 1j * s * eta * omz + 0j) ** (-eps)
        val = B * N * I * (K2 / (K2 - 1j * s * eta))
    else:                                                               # numerator c0 + c1 R, R = (l_T - (1-z)k_T)^2
        def num(r):                                                     # R = (1-z) r
            R = omz * r; lT = np.sqrt(R); l = (lp, ((lT ** 2) + (omz * t) ** 2) / (2 * lp), omz * t * o, lT * o, 0 * o)
            kk = (kp, m * o, t * o, 0 * o, 0 * o); S2 = 2 * (kp - lp) * (m - l[1]) - (t - l[2]) ** 2 - l[3] ** 2
            return pdf('rung', d, kk, l, phi) * S2 ** 2
        c0 = 2 * num(1.0) - num(2.0); c1 = num(2.0) - num(1.0); ok = (z > 1e-3) & (omz > 1e-6)
        check(np.max(abs(num(5.0) - c0 - 5 * c1)[ok] / abs(num(5.0))[ok]) < 1e-7, 'rung numerator linear in l_T^2')
        if nested: check(np.max(abs(c0[ok] / c1[ok])) < 1e-7, 'nested rung numerator proportional to l_T^2')
        c1 = c1 / omz
        if nested: I = c1 * omz ** 2 * base / G(1 - eps) * (eta * omz) ** (-eps) * (PI / 2) / math.sin(PI * eps / 2) if eta else 0 * o
        else: I = omz ** 2 * base * (c0 * G(1 + eps) * Dl ** (-1 - eps) + c1 * (1 - eps) * G(eps) * Dl ** (-eps))
        val = B * I
    return (w * val * dens(kp / Pp) * (PI / lp) * (PI / qm)).sum()
def tr_w(rp): return 2 * rp * 4 * Pp / 2                                # tr[g+ r g+ P]/2 = (2 r^+)(4 P^+)/2, vectors with N.N = 0

def integrals():
    print('2. integrals at fixed k^- = -0.4, k_T = 0.3, Q = 2 (C_F, 2 pi powers divided out)')
    ETA = (1e-2, 1e-4, 1e-6, 1e-8, 1e-10); worst = 0
    for eps in (-0.3, -0.45):
        for i in (1, 2):
            for g in GRAPHS:
                ref = top_value(g, eps, i, 2.0, -.4, .3, 0.0)
                if g != 'rung':
                    r = [abs(top_value(g, eps, i, 2.0, -.4, .3, e) / ref - 1) for e in ETA]
                    print(f'   eps={eps} F{i} {g} C_top/(Born x PDF) - 1:', ' '.join(f'{v:.1e}' for v in r), f' value {ref.real:+.6e}'); check(r[-1] < 1e-2 and r[-1] < r[0] / 50, f'{g} limit')
                v = [abs(top_value(g, eps, i, 2.0, -.4, .3, e, True) / ref) for e in ETA]
                rate = math.log(v[-2] / v[-1]) / math.log(100)
                print(f'   eps={eps} F{i} {g} |T_T T_top / C_top|:       ', ' '.join(f'{u:.1e}' for u in v), f' rate eta^{rate:.2f}'); check(abs(rate + eps) < .02, f'{g} nested rate')

def direct(g, chain, eps, i, Q, km, kT, n=121, nth=24):
    """exact graph (chain = ()) or T_{T} (chain = (T0,)) at fixed (k^-, k_T), eta = 0; l_T in 2 - 2 eps dimensions.
    l^- = s K^-, l_T = s K_T + r with K = k + q, so r^2 = s (1 - s) K^2; dl^+ d(l_T)/(l^+ p'^-) = ds dK^2 (r^2)^(-eps) d(angle)/K^-"""
    d = 4 - 2 * eps; qm = Q * Q / (2 * x * Pp); m, t = (0., 0.) if chain else (km, kT); pm = qm + m
    a, _, wa = de(n, 4.2); u, v, wu = de(n, 4.2); th, ang = np.array([PI / 2]), np.array([math.sqrt(PI) * G(.5 - eps) / G(1 - eps)])
    if not chain:                                                       # Gauss rule for the weight sin^(-2 eps)(theta) d theta
        j = np.arange(1, nth); la = -eps; bb = np.sqrt(np.where(j == 1, 1 / (2 * (1 + la)), j * (j + 2 * la - 1) / (4 * (j + la) * (j + la - 1.0))))
        c, vec = np.linalg.eigh(np.diag(bb, 1) + np.diag(bb, -1)); th = np.arccos(c); ang = ang[0] * vec[0] ** 2
    top = 2 * (1 - x) * Pp * pm - t * t; K2 = top * a[:, None, None]; s, sc = u[None, :, None], v[None, :, None]; r2 = s * sc * K2; r = np.sqrt(r2)
    w = (K2 + t * t) / (2 * pm); wt = top * wa[:, None, None] * wu[None, :, None] * r2 ** (-eps) * ang * PI ** (.5 - eps) / G(.5 - eps) * PI ** 2 / pm
    l1, l2 = s * t + r * np.cos(th), r * np.sin(th); lm = s * pm
    K2, s, l1, l2, lm, w, wt = (z.ravel() for z in np.broadcast_arrays(K2, s, l1, l2, lm, w, wt)); o = np.ones_like(w)
    y = term(g, chain, d, i, Q, (x * Pp + w, km * o, kT * o, 0 * o, 0 * o), ((l1 ** 2 + l2 ** 2) / (2 * lm), lm, l1, l2, 0 * o), 0.0, (Pp, 0, 0, 0, 0), w, None if g == 'rung' else K2)
    return (wt * y.real * dens(x + w / Pp)).sum()

def total():
    print('3. exact graph - T_{T} - C_top at k^- = -0.05, k_T = 0.1, eps = -0.3; expected power 2 + 2 eps = 1.4 in 1/Q')
    for g in GRAPHS:
        for i in (1, 2):
            out = []
            for Q in (2., 4., 8., 16., 32., 64.):
                e, t = direct(g, (), EP, i, Q, -.05, .1), direct(g, (T0,), EP, i, Q, -.05, .1); c = top_value(g, EP, i, Q, -.05, .1, 0.0).real
                out.append((e, t, c, (e - t - c) / c))
            print(f'   {g} F{i}: exact, T_T, C_top at Q = 2: ' + ' '.join(f'{v:+.4e}' for v in out[0][:3]) + '; at Q = 64: ' + ' '.join(f'{v:+.4e}' for v in out[-1][:3]))
            print('            (exact - T_T - C_top)/C_top at Q = 2, 4, 8, ..., 64: ' + ' '.join(f'{v[3]:+.2e}' for v in out) + f'; last power {math.log2(out[-2][3] / out[-1][3]):.2f}')
            check(all(abs(b[3]) < abs(a[3]) for a, b in zip(out, out[1:])) and abs(math.log2(out[-2][3] / out[-1][3]) - 1.4) < .1, f'{g} F{i} power')

if __name__ == '__main__':
    labellings(300); integrands(); integrals(); total()
    print('all checks passed' if not FAIL else f'{len(FAIL)} checks FAILED'); sys.exit(bool(FAIL))
