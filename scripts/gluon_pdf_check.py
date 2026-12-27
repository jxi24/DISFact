#!/usr/bin/env python3
"""Checks (a)-(e) of NOTES/design-gluon-pdf.md section 4. Run: python3 scripts/gluon_pdf_check.py  (about 45 s, numpy only)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gluon_pdf_lib import *
rng = np.random.default_rng(5)
G2 = {r: enumerate_gluon(2, contacts=r == 'a') for r in ('a', 'collins')}
G1 = {r: enumerate_gluon(1, contacts=r == 'a') for r in ('a', 'collins')}


def edges_T(g): return [n for n, e in enumerate(g.edges) if 0 in (e[0][0], e[1][0])]


def fixed(V, k, p, pick):
    """target momentum k in on the left, out on the right; p on edge `pick`, from the left end or from the ggg vertex."""
    g, fx = V.g, {}
    for n in edges_T(g):
        (a, _), (b, _) = V.E[n]
        w = b if a == 0 else a
        into = 1 if a == 0 else -1                     # edge direction 0->1 enters the graph
        fx[n] = k * (into if g.sides[w] else -into)
    if pick is not None:
        (a, _), (b, _) = V.E[pick]
        if g.cut(V.E[pick]): s = 1 if g.sides[a] else -1
        else: s = 1 if g.kinds[a] == C.GGG else -1
        fx[pick] = s * p
    return fx


def cutlines(g): return [n for n, e in enumerate(g.edges) if g.cut(e) and e[0][1][0] != 'e']


def real_sum(rule, k, p, T, lg='g/g', skip=lambda g: False, swap=None):
    tot = 0
    for g, cs in G2[rule]:
        if legs(g) != lg or C.support_zero(g) or skip(g) or len(cutlines(g)) != 1: continue
        E = g.edges
        V = Val(g, cs, rule, E, None if swap is None else list(swap.permutation(2 * len(E))))
        V.route(fixed(V, k, p, cutlines(g)[0]))
        tot += V.value(T)
    return tot


def fit(F, Rs=(25., 40, 60, 90, 130, 200)):
    """coefficient of 1/R^2 of F(R)"""
    A = np.array([[R**2, 1, R**-2, R**-4, R**-6, R**-8] for R in Rs]); W = np.array(Rs)**2
    return np.linalg.solve(A * W[:, None], np.array([F(R) for R in Rs]) * W)[2]


def ang(F, n=8): return lambda R: sum(F(R * np.cos(a), R * np.sin(a)) for a in 2 * pi * np.arange(n) / n) / n


def pole_real(z, k, T, lg='g/g', rule='a', **kw):
    kp = plus(k); pp = (1 - z) * kp
    F = lambda x, y: real_sum(rule, k, lc(pp, (x * x + y * y) / (2 * pp), x, y), T, lg, **kw)
    return fit(ang(F)) * pi / (2 * pp * (2 * pi)**3) / (z * kp)


def virtual(y, k, T, rule='a', left=True):
    """1/eps coefficient of the delta(k+ - xi P+) term, integrand in y = q+/k+ (q: gluon with the operator's transverse index)."""
    kp, tot, zero = plus(k), 0, []
    for g, cs in G2[rule]:
        if legs(g) != 'g/g' or C.support_zero(g) or cutlines(g): continue
        if any(x == C.GH for x in g.kinds): continue                 # colour f^{acc} = 0
        inner = [n for n, e in enumerate(g.edges) if e[0][1] == 'g' and n not in edges_T(g)]
        V = Val(g, cs, rule); v = [i for i in range(g.n) if g.kinds[i] == C.GGG]
        good = v and len(inner) == 2 and any({x[0] for x in g.edges[n]} == {0, v[0]} for n in edges_T(g))
        if good and not g.sides[v[0]]: continue                      # right side = complex conjugate, added below
        if good:
            # edge that ends at the operator (contact: either)
            op = [n for n in inner if any(g.kinds[x[0]] == C.OP for x in g.edges[n])][0]
            def F(x, w):
                q = lc(y * kp, .37, x, w); p = k - q
                V.route(fixed(V, k, q, op))
                num = V.value(T, den=False) * 1.
                A, B = (x * x + w * w) / (2 * y * kp), k_minus(k) - (p[1]**2 + p[2]**2) / (2 * plus(p))
                return num * -1j / (4 * y * kp * plus(p) * (B - A))
            tot += fit(ang(F)) * pi / (2 * pi)**3 * kp                # dq+ = kp dy
        else:
            pick = [n for n, e in enumerate(g.edges) if n not in edges_T(g) and e[0][1][0] in 'gqQ']
            for n in pick:
                try: V.route(fixed(V, k, lc(.4, .3, .7, -.2), n)); break
                except AssertionError: pass
            zero.append(abs(V.value(T, den=False, eta=.1)))
    return 2 * tot.real / kp, zero                                   # 1/(xi P+) from (7.43), P+ = 1


k_minus = lambda v: (v[0] - v[3]) / s2
Pgg = lambda z: 4 * CA * (z / (1 - z) + (1 - z) / z + z * (1 - z))
Pgq = lambda z: 2 * CF * (1 + (1 - z)**2) / z
k = lc(1.3, -.45, .4, -.3)
print('k^2 = %.4f' % dot(k, k))
B = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)); Mgen = B @ B.conj().T
Mt = Mgen.copy()
pr = np.eye(4) - np.outer(k, nlow) / plus(k); Mt = pr @ Mgen @ pr.T          # M~ of study-gluon-physics section 2
Mj = Mgen.copy(); Mj[0] = -Mj[3]; Mj[:, 0] = -Mj[:, 3]                      # M^{+nu} = 0 without a k admixture
tr = lambda M: (M[1, 1] + M[2, 2]).real
assert abs(nlow @ Mj).max() < 1e-12 and abs(nlow @ Mt).max() < 1e-12

print('\n(a0) contact basis (B44 (a)) against single endpoint with the total momentum (Collins (7.52)), pointwise')
for M in (Mgen, Mj):
    p = lc(.5, (.9**2 + .2**2) / 1., .9, .2)
    a, c = real_sum('a', k, p, Pair(M)), real_sum('collins', k, p, Pair(M))
    print('   real cuts  %.10f %.10f   rel %.1e' % (a.real, c.real, abs(a - c) / abs(a)))
vv = [[virtual(y, k, Pair(Mgen), r)[0] for y in (.3, .7)] for r in ('a', 'collins')]
print('   virtual    y=.3, .7: contact basis %.8f %.8f, Collins %.8f %.8f; sums %.8f %.8f' % (*vv[0], *vv[1], sum(vv[0]), sum(vv[1])))
print('   (the contact graph is symmetric in y <-> 1-y, so only the sum of the two points can agree)')

print('\n(a1) quark target: pole / P_gq, normalized to f0_q = tr[g+ Phi]/2')
D = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)); Phi = D @ D.conj().T @ GU[0]
f0 = np.trace(gplus @ Phi) / 2 / plus(k)
for z in (.1, .35, .6, .9):
    r = pole_real(z, k, Pair(Phi, True), 'q/q~') / f0
    b = -pole_real(z, k, Pair(Phi.T, True), 'q~/q') / f0          # antiquark: transposed matrix, sign of the cut antiquark line
    print('   z=%.2f  quark %.8f  antiquark %.8f  P_gq %.8f' % (z, r.real, b.real, Pgq(z)))

print('\n(a2) gluon target, z < 1: pole / (M~^jj)')
for nm, M in (('M+=0', Mj), ('M~', Mt), ('general M', Mgen)):
    n = tr(pr @ M @ pr.T)
    print('  ', nm, *['z=%.2f %.7f (P %.7f)' % (z, (pole_real(z, k, Pair(M)) / n).real, Pgg(z)) for z in (.15, .5, .85)])

print('\n(a2e) what the pole contains beyond P_gg M~^jj: fit to e(z) Re[k^2 M^{++} - k^+ k_nu M^{+nu}]/(k^+)^2, three random M')
for z in (.3, .5, .8):
    es = []
    for i in range(3):
        r = np.random.default_rng(100 + i); b = r.normal(size=(4, 4)) + 1j * r.normal(size=(4, 4)); M = b @ b.conj().T
        Mpp = nlow @ M @ nlow; kM = nlow @ M @ (gm @ k)
        es.append(((pole_real(z, k, Pair(M)) - Pgg(z) * tr(pr @ M @ pr.T)).real / ((dot(k, k) * Mpp - plus(k) * kM).real / plus(k)**2)))
    print('   z=%.1f  e(z)/CA =' % z, *['%.5f' % (e / CA) for e in es], ' 2(1-z)/z = %.5f' % (2 * (1 - z) / z))

print('\n(a3) delta(1-z) part, M+=0')
c = 4 * CA; x, w = np.polynomial.legendre.leggauss(12); x, w = (x + 1) / 2, w / 2
for nm, M in (('M+=0', Mj), ('general M', Mgen)):
    n = tr(pr @ M @ pr.T) * plus(k)
    val = [virtual(y, k, Pair(M)) for y in x]
    I = sum(wi * (v[0] / n + c / (1 - y)) for wi, v, y in zip(w, val, x))
    print('  ', nm, 'integral of V + 4CA/(1-y): %.8f = %.6f CA;  largest of the other virtual graphs %.1e' % (I, I / CA, max(max(v[1]) for v in val)))
    if nm == 'M+=0': dv = I
for nf in (3, 5):
    Z3 = 5 / 3 * CA - 4 / 3 * nf * TR
    print('   nf=%d: virtual + delta_3 = %.8f, textbook (11CA-4nfTR)/3 = %.8f' % (nf, dv + Z3, (11 * CA - 4 * nf * TR) / 3))

print('\n(b) relabelling: half-edge order permuted at random, all real cuts of g/g, three-leg graphs at order 1')
p = lc(.5, .85, .9, .2); r0 = real_sum('a', k, p, Pair(Mgen))
print('   order 2: max rel. change %.1e' % max(abs(real_sum('a', k, p, Pair(Mgen), swap=np.random.default_rng(i)) / r0 - 1) for i in range(10)))


class Three:
    """legs (k1,a,mu),(k2,b,nu) left and k1+k2 right; symmetric under exchange of the two left legs, or not."""
    stable = False
    def __init__(s, k1, k2, sym=True):
        s.k1, s.k2 = k1, k2; r = np.random.default_rng(9)
        s.X = [r.normal(size=(4, 4, 4)) for _ in (0, 1)]; s.sym = sym
    def tensor(s, a, b):
        """amplitude for momenta (a, b) of the first and second leg: f^{abc} X(k1, k2)"""
        if np.allclose(a, s.k1): return f, s.X[0]
        return -f if s.sym else f, s.X[0].transpose(1, 0, 2)
    def __call__(s, V, tl, ix):
        L = [h for h in tl if V.g.sides[V.vtx(h)]]; R = [h for h in tl if not V.g.sides[V.vtx(h)]][0]
        L = sorted(L, key=lambda h: V.hs.index(h))
        c, X = s.tensor(*[V.inn(h) for h in L])
        # colour index order follows the legs
        return [c, [ix[L[0]][0], ix[L[1]][0], ix[R][0]], X, [ix[L[0]][1], ix[L[1]][1], ix[R][1]]]


def order1(rule, T, k1, k2, seed=None):
    tot = 0
    for g, cs in G1[rule]:
        if legs(g) != 'gg/g': continue
        n = edges_T(g); L = [i for i in n if g.sides[max(g.edges[i][0][0], g.edges[i][1][0])]]
        R = [i for i in n if i not in L][0]
        for a, b in ((k1, k2), (k2, k1)):                             # the loop integral covers both assignments
            V = Val(g, cs, rule, None, None if seed is None else list(np.random.default_rng(seed).permutation(2 * len(g.edges))))
            fx = {}
            for i, q in zip(L + [R], (a, b, -(k1 + k2))): fx[i] = q * (1 if V.E[i][0][0] == 0 else -1)
            V.route(fx); tot += V.value(T)
    return tot


k1, k2 = lc(.8, -.3, .2, .5), lc(.5, -.2, -.6, .1)
T = Three(k1, k2)
o = [order1('a', T, k1, k2, i) for i in (None, 1, 2, 3)]
print('   order 1, ggg|g: value %.8f%+.8fi, max rel. change %.1e; Collins rule rel. diff. %.1e' % (
    o[0].real, o[0].imag, max(abs(x / o[0] - 1) for x in o), abs(order1('collins', T, k1, k2) / o[0] - 1)))
bad = Three(k1, k2, sym=False); o = [order1('a', bad, k1, k2, i) for i in range(6)]
print('   control, target amplitude without the exchange law: spread %.2f' % (max(abs(x - o[0]) for x in o) / max(map(abs, o))))

print('\n(c) momentum sum rule, int z (...) dz, from the computed poles')
x, w = np.polynomial.legendre.leggauss(8); x, w = (x + 1) / 2, w / 2
gq = sum(wi * z * (pole_real(z, k, Pair(Phi, True), 'q/q~') / f0).real for z, wi in zip(x, w))
print('   quark: gluon part %.8f, quark part of the known P_qq %.8f' % (gq, -8 / 3 * CF))
n = tr(Mj)
gg = sum(wi * (z * (pole_real(z, k, Pair(Mj)) / n).real - c / (1 - z)) for z, wi in zip(x, w))
nf = 5; qg = 2 * nf * sum(wi * z * 2 * TR * (z * z + (1 - z)**2) for z, wi in zip(x, w))
print('   gluon, nf=5: real %.8f + virtual %.8f + delta_3 %.8f + quarks (P_qg known) %.8f = %.1e' % (
    gg, dv, 5 / 3 * CA - 4 / 3 * nf * TR, qg, gg + dv + 5 / 3 * CA - 4 / 3 * nf * TR + qg))

print('\n(d) order 0 on the target "massive quark -> gluon + quark": operator graph against |psi|^2 of the light-front wave functions')
m = .7; P = lc(1., m * m / 2)
for xi, kT in ((.2, .4), (.5, .9), (.8, .15)):
    q = lc(1 - xi, (kT**2 + m * m) / (2 * (1 - xi)), kT, 0); l = P - q
    # coupling 1, colour 1: M^{mu nu} = 1/2 tr[(P+m) gamma^mu (q+m) gamma^nu] / l^4 (two Feynman propagators, (-i g)(i g) signs = +1)
    M = np.array([[np.trace((sl(P) + m * np.eye(4)) @ GU[a] @ (sl(q) + m * np.eye(4)) @ GU[b]) for b in range(4)] for a in range(4)]) / 2 / dot(l, l)**2
    g, cs = enumerate_gluon(0)[0]
    V = Val(g, cs); V.route(fixed(V, l, None, None))
    val = V.value(Pair(M)).real / xi / (2 * (1 - xi) * (2 * pi)**3)   # dk- d^2kT / (2 pi)^4 * 2 pi delta(q^2 - m^2) / (xi P+)
    phi2 = 1 / xi / (m * m - (kT**2 + m * m) / (1 - xi) - kT**2 / xi)**2     # x = 1 - xi is the quark's fraction
    xq = 1 - xi
    lf = 2 * (kT**2 / (xq * (1 - xq))**2 + kT**2 / (1 - xq)**2 + (m - m / xq)**2) * phi2 / (16 * pi**3)
    print('   xi=%.1f kT=%.2f  graph %.10f  wave functions %.10f  rel %.1e' % (xi, kT, val, lf, abs(val / lf - 1)))

print('\n(e) operator pair as a line (gluonOpTerms) against the product of the two endpoints')
worst = 0
for i in range(5):
    A, Bv, q, qp = np.random.default_rng(i).normal(size=(4, 4)); K = 1.7
    ends = (1j * linear(q, lc(K, 0)) @ A) @ (1j * linear(qp, lc(K, 0)) @ Bv) / K
    qT, qpT = (np.array([0, v[1], v[2], 0]) for v in (q, qp)); nb = lc(1, 0); n = nup
    terms = [(-K, None, None), (K, n, nb), (K, nb, n), (1, qpT, n), (1, n, qT), (q[1:3] @ qp[1:3] / K, n, n)]
    val = sum(c * (dot(A, Bv) if a is None else dot(A, a) * dot(Bv, b)) for c, a, b in terms)
    worst = max(worst, abs(val - ends))
print('   largest difference %.1e' % worst)
