#!/usr/bin/env python3
"""N0 of #288: checks of gluon_pdf_lean_defs.py (NOTES/design-gluon-pdf.md section 8). Run: python3 scripts/gluon_pdf_check_d.py
(i) d = 4 against the evaluator of gluon_pdf_lib.py, graph by graph; (iii-a) d = 5, 6, 7 against the same evaluator with explicit components;
(ii) label and slot order; (iii-b) splitting functions in d dimensions (sympy); (iv) poles; (v) order 0; (vi) sign of ggg right of the cut."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp
import gluon_pdf_lib as L
import gluon_pdf_lean_defs as D
C = L.C; rng = np.random.default_rng(11); s2 = 2 ** .5; pi = np.pi


def to_lc(v): return ((v[0] + v[3]) / s2, (v[0] - v[3]) / s2, v[1], v[2], v[4] if len(v) > 4 else 0.)


def set_dim(n):
    """explicit components for gluon_pdf_lib: mu = 0..3, then n - 4 extra spatial directions; spinors doubled for n > 4 (n <= 7)."""
    L.gm = np.diag([1.] + [-1.] * (n - 1)); e = np.eye(n)
    L.nlow = (e[0] + e[3]) / s2; L.nup = (e[0] - e[3]) / s2
    T = [1, 2] + list(range(4, n)); L.dj = e[T]
    base = [np.kron(L.Z, L.I2)] + [np.kron(1j * L.Y, s) for s in (L.X, L.Y, L.Z)]
    if n > 4:
        g5 = 1j * base[0] @ base[1] @ base[2] @ base[3]
        base = [np.kron(b, L.I2) for b in base] + [np.kron(g5, 1j * s) for s in (L.X, L.Y, L.Z)][:n - 4]
    L.GU = np.array(base); L.GL = np.einsum('mn,nab->mab', L.gm, L.GU)
    for a in L.GU:
        for b in L.GU: assert np.allclose(a @ b + b @ a, 2 * np.eye(len(a)) * (L.gm[[np.allclose(a, x) for x in L.GU].index(True), [np.allclose(b, x) for x in L.GU].index(True)]))
    def lc(p, m, x=0., y=0.): r = np.zeros(n); r[0], r[1], r[2], r[3] = (p + m) / s2, x, y, (p - m) / s2; return r
    L.lc = lc
    L.linear = lambda q, K=None: -1j * (L.plus(q if K is None else K) * L.dj - np.outer(q[T], L.nlow))


class Rand:
    """target tensor (colour) x (Lorentz) over all legs, legs in edge order; legs carry 4-dimensional indices"""
    stable = False
    def __init__(s, col, M): s.col, s.M = col, M
    def __call__(s, V, tl, ix):
        n = len(L.gm); tl = sorted(tl, key=lambda h: h[0]); M = s.M
        if V.fld(tl[0]) == 'g':
            for ax in range(M.ndim): M = np.concatenate([M, np.zeros(M.shape[:ax] + (n - 4,) + M.shape[ax + 1:])], axis=ax)
        elif n > 4: M = np.kron(M, np.eye(2)) / 2
        return [s.col, [ix[h][0] for h in tl], M, [ix[h][1] for h in tl]]


def route(g, fx):
    """conservation at every non-target vertex, one unknown at a time; momentum along edge end 0 -> end 1"""
    m = {e: tuple(p) for e, p in fx.items()}
    zero = tuple(0 * x for x in next(iter(m.values())))
    while len(m) < len(g.edges):
        for v in range(1, g.n):
            unk = [(e, x) for e in range(len(g.edges)) if e not in m for x in (0, 1) if g.edges[e][x][0] == v]
            if len(unk) == 1 or (unk and False):
                e, x = unk[0]; tot = zero
                for f, p in m.items():
                    for y in (0, 1):
                        if g.edges[f][y][0] == v: tot = tuple(a + (b if y == 0 else -b) for a, b in zip(tot, p))
                m[e] = tuple(-a for a in tot) if x == 0 else tot; break
        else: return None
    return m


def make(g, fx, seed=None, **kw):
    """Term of the class g with labels permuted at random; returns the term and the target half-edges in edge order"""
    m, nH = route(g, fx), 2 * len(g.edges)
    if m is None: return None
    pv, ph = list(range(g.n)), list(range(nH))
    if seed is not None: r = np.random.default_rng(seed); pv, ph = list(map(int, r.permutation(g.n))), list(map(int, r.permutation(nH)))
    kind, side = [None] * g.n, [None] * g.n
    nm = {C.T: 'T', C.OP: 'op', C.EIK: 'eik', C.GGG: 'ggg', C.QQG: 'qqg'}
    for v in range(g.n): kind[pv[v]], side[pv[v]] = nm.get(g.kinds[v], g.kinds[v]), g.sides[v]
    vtx, fld, pair, mom, legs = [0] * nH, [0] * nH, [0] * nH, [0] * nH, []
    for e, ends in enumerate(g.edges):
        for x in (0, 1):
            h = ph[2 * e + x]; vtx[h], fld[h], pair[h] = pv[ends[x][0]], ends[x][1], ph[2 * e + 1 - x]
            mom[h] = m[e] if x == 0 else tuple(-a for a in m[e])
            if ends[x][0] == 0: legs.append(h)
    cut = next(h for h in range(nH) if fld[h] == 'e' and side[vtx[h]] and not side[vtx[pair[h]]])
    return D.Term(kind, side, vtx, fld, pair, mom, mom[cut][0], **kw), legs


edges_T = lambda g: [n for n, e in enumerate(g.edges) if 0 in (e[0][0], e[1][0])]


def sample(g, dim, r):
    """target momenta (4-dimensional) and loop momentum p (with an extra component for dim > 4); p on the first edge that fixes the routing"""
    fx, T = {}, edges_T(g); tot = {True: np.zeros(4), False: np.zeros(4)}
    for i, n in enumerate(T):
        (a, _), (b, _) = g.edges[n]; w = b if a == 0 else a; q = np.array([1 + r.random(), r.normal(), *r.normal(size=2)])
        S = g.sides[w]
        last = i == len(T) - 1
        if last: q = (tot[not S] - tot[S]) if len(T) > 1 and any(g.sides[g.edges[k][1][0] or g.edges[k][0][0]] != S for k in T[:-1]) else -tot[S]
        tot[S] = tot[S] + q
        fx[n] = tuple(np.append(q * ((1 if a == 0 else -1) * (1 if S else -1)), 0.))
    if route(g, fx) is not None: return fx
    p = (.4 + r.random(), r.normal(), *r.normal(size=2), 1. if dim > 4 else 0.)
    for n, e in enumerate(g.edges):
        if n not in T and e[0][1] != 'e' and route(g, {**fx, n: p}) is not None: return {**fx, n: p}


def cart(p, rho, n):
    v = np.zeros(n); v[0], v[1], v[2], v[3] = (p[0] + p[1]) / s2, p[2], p[3], (p[0] - p[1]) / s2
    if n > 4: v[4:] = p[4] * rho * UN[n]                       # any direction in the extra dimensions
    return v
UN = {n: (lambda u: u / np.linalg.norm(u))(rng.normal(size=n - 4)) for n in (5, 6, 7)}


def quark_flip(g):
    """-1 for a fermion flow that crosses the cut from right to left: gluon_pdf_lib takes the cut slash along the flow, [GE.E22] with positive energy"""
    if L.legs(g) != 'q~/q': return 1
    return -1 if any(g.cut(e) and e[0][1][0] in 'qQ' for e in g.edges) else 1


def run():
    print('(i), (iii-a) graph by graph: lorentzNetD x colour against explicit components in n dimensions (random target tensors, rho^2 = -lsq)')
    ok = True
    for k in (0, 1, 2):
        for n in (4, 5, 6, 7):
            set_dim(n); st, worst, big = Counter(), 0, 0
            for ig, (g, _) in enumerate(L.enumerate_gluon(k, contacts=False)):
                lg = L.legs(g)
                if any(x in (C.GH, C.G4) for x in g.kinds): st['ghost or gggg vertex: out of scope'] += 1; continue
                r = np.random.default_rng(100 * k + ig); fx = sample(g, n, r)
                if fx is None: st['no routing'] += 1; continue
                rho = .8; nl = len(edges_T(g)); q = 'q' in lg
                col = r.normal(size=(3 if q else 8,) * nl); M = r.normal(size=(4,) * nl) + 1j * r.normal(size=(4,) * nl)
                V = L.Val(g, (), 'collins'); V.route({e: cart(p, rho, n) for e, p in fx.items()})
                a = V.value(Rand(col, M), den=False, eta=.1) * C.aut(g) * quark_flip(g)
                t, legs = make(g, fx, seed=ig, lsq=-rho ** 2 if n > 4 else 0., eta=.1, den=False)
                qleg = q and t.field[legs[0]][0] != 'q'
                b = D.gluonOpPre(t, (col.T if qleg else col, M.T if qleg else M), n if n > 4 else 4., legs[::-1] if qleg else legs) * t.K
                st['compared, both 0' if abs(a) < 1e-9 and abs(b) < 1e-9 else 'compared, not 0'] += 1
                e = abs(a - b) / max(abs(a), 1.); worst = max(worst, e); big = max(big, abs(a))
                if e > 1e-10: ok = False; print('   MISMATCH k=%d n=%d %s %s: %s %s' % (k, n, lg, C.show(g)[0], a, b))
            print('   order %d, n = %d: largest rel. difference %.1e; %s' % (k, n, worst, dict(st)))
    set_dim(4); return ok


def klass(k, lg, pred=lambda g: True):
    return [g for g, _ in L.enumerate_gluon(k, contacts=False) if L.legs(g) == lg and not C.support_zero(g) and C.GH not in g.kinds and pred(g)]


ncut = lambda g: len([1 for e in g.edges if g.cut(e) and e[0][1] != 'e'])


def kin(g, k, p, vtx=None):
    """k into the graph on the left and out on the right; p on the cut line (left to right), or from the ggg vertex to the operator"""
    fx = {}
    for n in edges_T(g):
        (a, _), (b, _) = g.edges[n]; w = b if a == 0 else a; fx[n] = tuple(x * (1 if a == 0 else -1) * (1 if g.sides[w] else -1) for x in k)
    if p is None: return fx
    for n, e in enumerate(g.edges):
        if n in fx or e[0][1] == 'e': continue
        a, b = e[0][0], e[1][0]
        if vtx is None and g.cut(e): fx[n] = tuple(x * (1 if g.sides[a] else -1) for x in p); return fx
        if vtx is not None and {g.kinds[a], g.kinds[b]} == {C.OP, C.GGG}: fx[n] = tuple(x * (1 if g.kinds[a] == C.GGG else -1) * (1 if g.sides[a] else -1) for x in p); return fx
    return None


REAL = klass(2, 'g/g', lambda g: ncut(g) == 1); QUA = klass(2, 'q/q~'); AQ = klass(2, 'q~/q')


def value(g, k, p, col, M, d=4., vtx=None, seed=None, **kw):
    kd = {x: kw.pop(x) for x in ('lsq', 'extra', 'eta', 'den') if x in kw}
    t, legs = make(g, kin(g, k, p, vtx), seed, **kd)
    left = lambda h: t.side[t.vtx[t.pair[h]]]
    legs = sorted(legs, key=lambda h: not left(h))
    if t.field[legs[0]] == 'q' or t.field[legs[0]][0] == 'q': pass
    elif t.field[legs[0]] != 'g': legs, col = legs[::-1], col.T
    return D.gluonOpPre(t, (col, M), d, legs, **kw) / C.aut(g)


def relabel():
    print('\n(ii) half-edge/vertex labels and slot order of ggg: every class that is not 0, random targets, d = 3.3, r = 2')
    w1 = w2 = 0; n1 = n2 = 0
    for k in (0, 1, 2):
        for ig, (g, _) in enumerate(L.enumerate_gluon(k, contacts=False)):
            if any(x in (C.GH, C.G4) for x in g.kinds): continue
            r = np.random.default_rng(100 * k + ig); fx = sample(g, 5, r); lg = L.legs(g); nl = len(edges_T(g)); q = 'q' in lg
            if fx is None: continue
            col = r.normal(size=(3 if q else 8,) * nl); M = r.normal(size=(4,) * nl)
            def ev(seed, slots={}):
                t, legs = make(g, fx, seed=seed, lsq=-.64, eta=.1, den=False)
                if q and t.field[legs[0]][0] != 'q': legs = legs[::-1]
                return D.gluonOpPre(t, (col, M), 3.3, legs, slots=slots), t
            a, t = ev(None)
            if abs(a) < 1e-9: continue
            for s in range(4): w1 = max(w1, abs(ev(s)[0] / a - 1)); n1 += 1
            vs = t.verts('ggg'); P = list(D.itertools.permutations(range(3)))
            for o in D.itertools.product(P, repeat=len(vs)):
                if vs and nl < 4: w2 = max(w2, abs(ev(None, dict(zip(vs, o)))[0] / a - 1)); n2 += 1
    print('   largest rel. change: %d relabellings %.1e, %d slot orders %.1e' % (n1, w1, n2, w2))


def ddep():
    print('\n(iii-c) dependence on d at fixed momenta (r = 2): value(d) is a polynomial of degree 1; second difference at d = 3.1, 4.2, 5.3, 6.4')
    for nm, gs, nc, M in (('ladder and mirror pair', REAL, 8, None), ('quark target', QUA, 3, None)):
        r = np.random.default_rng(3); k = (1.1, -.4, .3, .2, 0.); p = (.5, .8, .6, -.3, 1.); A = r.normal(size=(4, 4))
        for g in gs:
            v = [value(g, k, p, np.eye(nc) / nc, A, d, lsq=-.5) for d in (3.1, 4.2, 5.3, 6.4)]
            if abs(v[0]) > 1e-12: print('   %-24s slope/value(4.2) = %+.6f, second difference/value %.1e, %.1e' % (nm, ((v[1] - v[0]) / 1.1 / v[1]).real, abs((v[2] - 2 * v[1] + v[0]) / v[1]), abs((v[3] - 2 * v[2] + v[1]) / v[1])))


def splitting():
    print('\n(iii-b) real poles in d dimensions, on-shell k = (1, 0, 0_T), coefficient of 1/l_T^2, r = 0 (l_T averaged over d - 2 dimensions), sympy')
    z, d, R = sp.symbols('z d R', positive=True); eps = (4 - d) / 2
    D.PI = sp.pi; k = (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0)); p = (1 - z, R / (2 * (1 - z)), sp.Integer(0), sp.Integer(0), sp.Integer(1))
    meas = R * sp.pi / (2 * (1 - z) * (2 * sp.pi) ** 3)
    Pgg = 4 * 3 * (z / (1 - z) + (1 - z) / z + z * (1 - z)); Pgq = 2 * sp.Rational(4, 3) * ((1 + (1 - z) ** 2) / z - eps * z)
    ex = lambda c: sp.nsimplify(round(float(np.real(c)), 12)) if abs(np.imag(c)) < 1e-12 else sp.nsimplify(complex(c), rational=True)
    def terms(g, mode, **kw):
        t, legs = make(g, kin(g, k, p), None, lsq=-R, extra=False)
        n = t.field[legs[0]] == 'g' and 8 or 3
        c = np.sum(D.gluonColorD(t, legs) * np.eye(n) / n); I = sp.I; cc = sp.Rational(1) * ex(c.real) + I * ex(c.imag)
        if mode == 'q': v = D.lorentzNetD(t, d, {}, I=I, trace=k[:4]) / 2          # Phi = k-slash / 2: f0_q = 1
        elif mode == '4': v = sum(D.lorentzNetD(t, d, {h: D.BASIS[m] for h in legs}, I=I) for m in (1, 2)) / 2      # M^{11} = M^{22} = 1/2
        else:
            w = 1 / (d - 2); h = [t.pair[x] for x in legs]                          # [G.37.E15] gluonDensity without the colour 1/8
            v = D.lorentzNetD(t, d, {}, I=I, tgtline=(h[0], h[1], [(-w, D.LABEL, D.LABEL), (w, D.vec(D.N), D.vec(D.NB)), (w, D.vec(D.NB), D.vec(D.N))]))
        return cc * v / C.aut(g) * meas
    for nm, gs, mode, P, ref in (('P_gq, quark target', QUA, 'q', Pgq, '2 C_F [(1+(1-z)^2)/z - eps z]'),
                                 ('P_gg, 4-dim. target M^{ij} ~ delta^{ij}', REAL, '4', Pgg, '4 C_A [z/(1-z) + (1-z)/z + z(1-z)]'),
                                 ('P_gg, d-dim. average over d-2 polarizations', REAL, 'd', Pgg, 'the same, no eps')):
        v = sp.factor(sp.simplify(sum(terms(g, mode) for g in gs)))
        print('   %-45s = %s\n      minus literature %s: %s' % (nm, v, ref, sp.simplify(v - P)))
        if mode == '4': print('      graph by graph:', [sp.factor(sp.simplify(terms(g, mode))) for g in gs])
    D.PI = np.pi
    print('   the same with r = 2: physical l_T in 2 dimensions, rho^2 in d - 4, averages E[rho^2/l^2] = (d-4)/(d-2), E[rho^4/l^4] = (d-4)/d')
    Pq = lambda z, d: 8 / 3 * ((1 + (1 - z) ** 2) / z - (4 - d) / 2 * z); Pg = lambda z, d: 12 * (z / (1 - z) + (1 - z) / z + z * (1 - z))
    k = (1., 0., 0., 0., 0.); phi = D.slash((1, 0, 0, 0)) / 2; M = np.diag([0, .5, .5, 0])
    for zz, dd in ((.3, 3.7), (.7, 3.2), (.5, 4.6)):
        def avg(gs, col, M):
            f = []
            for t in (.2, .6, 1.):
                f.append(np.mean([sum(value(g, k, (1 - zz, 1 / (2 * (1 - zz)), (1 - t) ** .5 * np.cos(a), (1 - t) ** .5 * np.sin(a), 1.), col, M, dd, lsq=-t) for g in gs) for a in 2 * pi * np.arange(8) / 8]))
            c = np.linalg.solve(np.vander([.2, .6, 1.], 3), f)
            return ((c[2] + c[1] * (dd - 4) / (dd - 2) + c[0] * (dd - 4) / dd) * pi / (2 * (1 - zz) * (2 * pi) ** 3)).real
        print('   z=%.1f d=%.1f  gq %.10f (%.10f)   gg %.10f (%.10f)' % (zz, dd, avg(QUA, np.eye(3) / 3, phi), Pq(zz, dd), avg(REAL, np.eye(8) / 8, M), Pg(zz, dd)))


def poles():
    print('\n(iv) poles of section 4 at d = 4 from the new definitions, off-shell k')
    k = to_lc(L.lc(1.3, -.45, .4, -.3)); kp = k[0]; r = np.random.default_rng(7)
    fit = lambda F, Rs=(25., 40, 60, 90, 130, 200): np.linalg.solve(np.array([[R**2, 1, R**-2, R**-4, R**-6, R**-8] for R in Rs]) * np.array(Rs)[:, None]**2, np.array([F(R) for R in Rs]) * np.array(Rs)**2)[2]
    ang = lambda F, n=8: lambda R: sum(F(R * np.cos(a), R * np.sin(a)) for a in 2 * pi * np.arange(n) / n) / n
    def real(gs, z, col, M):
        pp = (1 - z) * kp
        return fit(ang(lambda x, y: sum(value(g, k, (pp, (x * x + y * y) / (2 * pp), x, y, 0.), col, M) for g in gs))) * pi / (2 * pp * (2 * pi)**3)
    A = r.normal(size=(4, 4)) + 1j * r.normal(size=(4, 4)); M = A @ A.conj().T; Phi = M @ D.GAM[0]
    M[0] = -M[3]; M[:, 0] = -M[:, 3]                           # no A^+ component (D1)
    n = (M[1, 1] + M[2, 2]).real; f0 = np.trace(D.slash(D.N) @ Phi) / 2 / kp
    for z in (.1, .35, .6, .9):
        q, a = real(QUA, z, np.eye(3) / 3, Phi) / f0, real(AQ, z, np.eye(3) / 3, Phi) / f0
        print('   z=%.2f  quark %.8f antiquark %.8f (%.8f)   gluon %.8f (%.8f)' % (z, q.real, a.real, 8 / 3 * (1 + (1 - z)**2) / z, real(REAL, z, np.eye(8) / 8, M).real / n, 12 * (z / (1 - z) + (1 - z) / z + z * (1 - z))))
    V = [g for g in klass(2, 'g/g', lambda g: ncut(g) == 0 and C.GGG in g.kinds) if kin(g, k, k, 1) and route(g, kin(g, k, k, 1))]
    def virt(y, g):
        def F(x, w):
            q = (y * kp, .37, x, w, 0.); p = [a - b for a, b in zip(k, q)]
            t, legs = make(g, kin(g, k, q, 1), None, den=False); legs = sorted(legs, key=lambda h: not t.side[t.vtx[t.pair[h]]])
            num = D.gluonOpPre(t, (np.eye(8) / 8, M), 4., legs) / C.aut(g)
            return num * (-1j if g.sides[g.kinds.index(C.GGG)] else 1j) / (4 * y * kp * p[0] * (k[1] - (p[2]**2 + p[3]**2) / (2 * p[0]) - (x * x + w * w) / (2 * y * kp)))
        return fit(ang(F)) * pi / (2 * pi)**3 * kp
    x, w = np.polynomial.legendre.leggauss(12); x, w = (x + 1) / 2, w / 2
    v = np.array([[virt(y, g) for y in x] for g in V]) / (n * kp)       # delta(k^+ - xi P^+) = delta(1 - z)/k^+; the operator's 1/K is in the value
    I = sum(w * (v.sum(0) + 12 / (1 - x)))
    print('   delta(1-z), %d virtual graphs: integral of V + 4CA/(1-y) = %.8f + %.1ei (2CA = 6); mirror graphs conjugate to %.1e' % (len(V), I.real, abs(I.imag), max(abs(v[0] - v[1].conj()))))


def order0():
    print('\n(v) order 0: gluonOpPre = (1/K) sum_j (K A^j - k^j A^+)(K B^j - k^j B^+), colour delta_ab')
    g = klass(0, 'g/g')[0]; r = np.random.default_rng(1); k = (.7, -.3, .4, .2, 0.); M = r.normal(size=(4, 4)); K = k[0]
    ends = np.array([[K * b[j] - k[j] * b[0] for j in (2, 3)] for b in D.BASIS]); ref = np.einsum('mj,nj,mn', ends, ends, M) / K
    c = r.normal(size=(8, 8))
    print('   %.12f against %.12f' % (value(g, k, None, c, M, 3.3).real, ref * np.trace(c)))
    M[0] = -M[3]; M[:, 0] = -M[:, 3]
    print('   no A^+: %.12f against K M^{jj} = %.12f' % (value(g, k, None, np.eye(8) / 8, M, 3.3).real, K * (M[1, 1] + M[2, 2])))
    d = sp.symbols('d'); t, legs = make(g, kin(g, (1, 0, 0, 0, 0), None), None); h = [t.pair[x] for x in legs]; w = 1 / (d - 2)
    print('   density [G.37.E15], k = (1,0,0_T):', sp.simplify(D.lorentzNetD(t, d, {}, tgtline=(h[0], h[1], [(-w, D.LABEL, D.LABEL), (w, D.vec(D.N), D.vec(D.NB)), (w, D.vec(D.NB), D.vec(D.N))]))), '(expected k^+ = 1, [G.38.E2])')


def sign():
    print('\n(vi) ggg right of the cut: factor -1 there, against the present bosonRule / gggLorentzD (same factor on both sides, outgoing physical momenta)')
    k = (1., 0., 0., 0., 0.); z = .4; M = np.diag([0, .5, .5, 0]); p = (1 - z, 1 / (2 * (1 - z)), .6, .8, 0.); ko = (1., -.4, .3, .1, 0.)
    r = np.random.default_rng(4); A = r.normal(size=(4, 4)) + 1j * r.normal(size=(4, 4)); H = A @ A.conj().T; H[0] = -H[3]; H[:, 0] = -H[:, 3]
    V = [g for g in klass(2, 'g/g', lambda g: ncut(g) == 0 and C.GGG in g.kinds) if kin(g, k, k, 1) and route(g, kin(g, k, k, 1))]
    for sd in (True, False):
        v = [value(g, k, p, np.eye(8) / 8, M, sided=sd) * pi / (2 * (1 - z) * (2 * pi) ** 3) for g in REAL]
        n = [i for i, x in enumerate(v) if abs(x) > 1e-9]; two = [i for i in n if REAL[i].kinds.count(C.GGG) == 2]; a, b = [i for i in n if i not in two]
        ua, ub = [value(REAL[i], ko, p, np.eye(8) / 8, H, sided=sd) for i in (a, b)]
        w = [value(g, ko, (.4, .3, .5, -.2, 0.), np.eye(8) / 8, H, vtx=1, sided=sd) for g in V]
        print('   %-9s z = %.1f: ladder %.4f, mirror pair %.4f %.4f, sum %.4f (P_gg = %.4f)' % ('factor -1' if sd else 'present', z, v[two[0]].real, v[a].real, v[b].real, sum(v).real, 12 * (z / (1 - z) + (1 - z) / z + z * (1 - z))))
        print('             hermitian target, off shell: G_mirror / conj(G) = %.6f (real pair), %.6f (virtual pair)' % ((ub / ua.conjugate()).real, (w[1] / w[0].conjugate()).real))


if __name__ == '__main__':
    run(); relabel(); ddep(); splitting(); poles(); order0(); sign()
