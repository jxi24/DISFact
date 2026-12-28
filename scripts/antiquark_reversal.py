#!/usr/bin/env python3
"""Issue #268, step 1: antiquark target from quark target by reversing the quark line, order g_s^2 (numerics, no proof).
Run: python3 -I scripts/antiquark_reversal.py      (numpy; under a minute)

Reversal: R(G) has the same vertices, half-edges, pairing and sides; every quark/antiquark field is replaced by its dual.
Claim: disOneLoop(antiquark f, R(G)) = disOneLoop(quark f, G) for each labelled graph, F1 and F2.

ACCEPTANCE CRITERION (written before the first run, not to be changed afterwards).  PASS needs all of:
 (S) structure, exact: R is an involution on the classes of kept DIS graphs with g_s power 0 and 2, it exchanges the
     quark-target with the antiquark-target classes, no class is in both, |Aut| is kept; for each labelling
     the routing, cut lines, branch of [G.37.E33], hard shape, regions and sign exponent [GE.E12b] are the same.
 (N) numbers: for each quark-target class, 3 random labellings, 2 random points, 3 complex d, F1 and F2, both numerators
     [G.37.E28] agree to 1e-9 relative (relative to max(|a|,|b|); two values below 1e-12 x the size of the terms count
     as zero).  The same with K marks at either gluon end, with random collinear substitutions at vertices and
     lines, and with a regulated transverse direction (l_T slashes, [GE.E21]).
 (T) the reduction is right: at d = 4 and d = 6 the reduced trace equals the trace with explicit gamma matrices, both graphs, 1e-9.
 (C) controls: each of four wrong sign rules for the reversed line gives a mismatch (> 1e-3 relative) on at least one graph.
 (Z) at least one nonzero value in each class type: ladder, both interference cuts, struck line, both vertices, ctCurrent left
     and right, cut-line ctQuark left and right.

Changes after the first runs (criterion above untouched; the first run reported FAIL, plain terms already agreed to 6e-15):
 1. the sign of q: the imported route() has the photon source -1 left of the cut, [GE.5] qSource has +1;
 2. eta = 0.37 with random projections (a projected line has p^2 = 0, so eta = 0 gave 0/0);
 3. "size of the terms" is now the sum of the norms of the single words; before, it was the norm of their sum, so exact zeros counted as
    mismatches.  (T) has no zero clause above, but a zero trace has no relative error either: the rule of (N) is used there too.
 The number of nonzero comparisons is printed, since many projected K terms vanish.

Hand transliteration (not extracted from Lean) of GraphExpr.lean: quarkLineD, gluonTermsD, vertexLineD, ctVertexLineD, chainElemsD,
flatMatD, openChain, openReturns, onShellInsertion, struckLines, struckCt, hardShape; PartonicEval.lean: externalPoint, hardPoint,
externalInsertion, quarkContraction, quarkDISNumerator, disOneLoop (branches).  Graph list and routing: p4_k2_classify.py.
Not covered: the integrals over the numerators.  They only read data that (S) compares (coefficients, slopes, cut lines, weights).
"""
import itertools, os, random, sys
from collections import Counter
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p4_k2_classify as P
P.RG5B = True
pi = np.pi

# ---------------------------------------------------------------- Dirac matrices
s0, sx, sy, sz = np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
G4 = [np.kron(sz, s0)] + [np.kron(1j * sy, s) for s in (sx, sy, sz)]
g5 = 1j * G4[0] @ G4[1] @ G4[2] @ G4[3]
G6 = [np.kron(g, s0) for g in G4] + [np.kron(1j * g5, sx), np.kron(1j * g5, sy)]
met = np.array([1, -1, -1, -1, -1, -1.])
for g in (G4, G6):
    for m, n in itertools.product(range(len(g)), repeat=2):
        assert np.allclose(g[m] @ g[n] + g[n] @ g[m], 2 * met[m] * (m == n) * np.eye(len(g[0])))
LCv = lambda p, m, x=0., y=0.: np.array([p, m, x, y], float)              # LC: plus, minus, perp
dot = lambda a, b: a[0] * b[1] + a[1] * b[0] - a[2] * b[2] - a[3] * b[3]
mink = lambda k: np.array([(k[0] + k[1]) / 2 ** .5, k[2], k[3], (k[0] - k[1]) / 2 ** .5])
def slash(k, g=G4): v = mink(k); return sum(met[m] * v[m] * g[m] for m in range(4))
NB, N = LCv(1, 0), LCv(0, 1)                                              # n.k = k+ for wilsonDir = N

# ---------------------------------------------------------------- flat lines: list of (coeff, atoms)
V = lambda k: ('v', tuple(k))
fmul = lambda a, b: [(x * y, u + v) for x, u in a for y, v in b]
fsmul = lambda c, a: [(c * x, u) for x, u in a]
ONE = [(1, ())]
def prod(ls):
    r = ONE
    for l in reversed(ls): r = fmul(l, r)
    return r
def cpair(d, M):                                                          # [N.U3]
    if not M: return [(d, ())]
    return [(2, (M[-1],) + M[:-1])] + [(-c, w + (M[-1],)) for c, w in cpair(d, M[:-1])]
def elim(d, t):                                                           # [N.U8]
    c, w = t
    ks = [a[1] for a in w if a[0] == 'i']
    if not ks: return [t]
    a = next((x for x, y in zip(ks, ks[1:]) if x == y), ks[0])
    pos = [i for i, x in enumerate(w) if x == ('i', a)]
    if len(pos) != 2: raise ValueError('label not paired')
    i, j = pos
    return [r for c2, m in cpair(d, w[i + 1:j]) for r in elim(d, (c * c2, w[:i] + m + w[j + 1:]))]
def flatmat(ts, d, lsq):                                                  # [GE.E24g], scheme r = 0
    out = np.zeros((4, 4), complex)
    for c, w in ts:
        if c == 0: continue
        lt = [i for i, a in enumerate(w) if a[0] == 'l']
        if len(lt) % 2: continue
        if len(lt) > 2: return np.zeros((4, 4), complex)
        if lt:
            i, j = lt; f = c / (d - 2) * lsq
            rep = lambda x, y: w[:i] + (x,) + w[i + 1:j] + (y,) + w[j + 1:]
            ts2 = [(f, rep(('i', 999), ('i', 999))), (-f, rep(V(N), V(NB))), (-f, rep(V(NB), V(N)))]
        else: ts2 = [(c, w)]
        for t in ts2:
            for c2, u in elim(d, t):
                m = np.eye(4, dtype=complex)
                for a in u: m = m @ slash(a[1])
                out += c2 * m
    return out
def explicit(ts, g):                                                      # labels summed over all len(g) components
    out = np.zeros((len(g[0]),) * 2, complex)
    for c, w in ts:
        if c == 0: continue
        ls = sorted({a[1] for a in w if a[0] == 'i'})
        for v in itertools.product(range(len(g)), repeat=len(ls)):
            e = dict(zip(ls, v)); m = np.eye(len(g[0]), dtype=complex) * c
            for x in v: m = m * met[x]
            for a in w: m = m @ (g[e[a[1]]] if a[0] == 'i' else slash(a[1], g))
            out += m
    return out

# ---------------------------------------------------------------- colour
_l = np.zeros((8, 3, 3), complex)
for a, (i, j) in {0: (0, 1), 3: (0, 2), 5: (1, 2)}.items():
    _l[a][i, j] = _l[a][j, i] = 1; _l[a + 1][i, j] = -1j; _l[a + 1][j, i] = 1j
_l[2] = np.diag([1, -1, 0]); _l[7] = np.diag([1, 1, -2]) / 3 ** .5
TA = _l / 2
# order above: 0,1 | 2 | 3,4 | 5,6 | 7

# ---------------------------------------------------------------- labelled graphs
class Lab:
    def __init__(s, vtx, fld, pair, kinds, sides, S):
        s.vtx, s.fld, s.pair, s.kinds, s.sides, s.S = vtx, fld, pair, kinds, sides, S
        s.nH, s.nV, s.R = len(vtx), len(kinds), range(len(vtx))
        s.chords, s.lc, s.qc, s.iscut, s.tgt = P.route((None, vtx, fld, pair, kinds, sides), S, True, True)
        s.qc = [-x for x in s.qc]   # [GE.5] qSource is +1 left of the cut; the imported route() uses the opposite sign
        s.loops = len(s.chords)
        s.left = lambda h: sides[vtx[h]]
        s.cuts = [h for h in s.R if s.iscut(h) and s.left(h)]
        s.at = lambda h: kinds[vtx[h]] == P.T
        s.isout = lambda h: fld[h][0] == 'q'
        s.greps = [h for h in s.R if h < pair[h] and fld[h] == 'g']
    def rev(s): return Lab(s.vtx, [P.dual(f) if P.isq(f) else f for f in s.fld], s.pair, s.kinds, s.sides, s.S)
    def next(s, h):
        w = s.vtx[s.pair[h]]
        if s.kinds[w] == P.T: return None
        return next((k for k in s.R if s.vtx[k] == w and s.fld[k] == s.fld[h]), None)
    def walk(s, h):
        out = []
        for _ in s.R:
            h = s.next(h)
            if h is None: break
            out.append(h)
        return out
    def chain(s):                                                         # [GE.E24]
        h0 = next((h for h in s.R if s.at(h) and s.isout(h)), None)
        if h0 is None: return None
        hs = [h0] + s.walk(h0); on = {s.vtx[h] for h in hs[1:]}
        if sum(s.at(h) for h in s.R) != 2 or not s.at(s.pair[hs[-1]]): return None
        ok = all(k == P.T or (v in on and k in (P.QQG, P.CUR, P.CTQ, P.CTC)) for v, k in enumerate(s.kinds))
        return hs if ok else None
    def sign(s):                                                          # [GE.E12b], no closed lines when chain() is not None
        r = 0
        for h in s.R:
            if s.at(h) and s.isout(h):
                w = [x for x in [h] + s.walk(h) if not s.at(x) and not s.at(s.pair[x])]
                r += min(sum(s.left(x) == a and s.left(s.pair[x]) != a for x in w) for a in (True, False))
        for h in s.R:
            if s.isout(h) and not s.at(h):
                w = s.walk(h); r += h in w and all(h <= x and not s.iscut(x) for x in w)
        return r
    def vec(s, h): return tuple(s.lc[h]) + (s.qc[h],)
    def same(s, h, k): return s.vec(h) == s.vec(k) or s.vec(h) == s.vec(s.pair[k])
    def ext_ins(s):                                                       # [G.37.E21]
        return any(not s.at(h) and not s.at(s.pair[h]) and not s.iscut(h) and any(
            s.at(k) and s.fld[h] in (s.fld[k], P.dual(s.fld[k])) and s.same(h, k) for k in s.R) for h in s.R)
    def onshell(s):                                                       # [GE.E27b]
        return any(not s.iscut(h) and not s.at(h) and not s.at(s.pair[h]) and
                   any(s.iscut(k) and s.same(h, k) for k in s.R) for h in s.R)
    def struck(s):                                                        # [GE.E27q], [GE.E27r]
        outs = [h for h in s.R if s.isout(h) and not s.tgt(h)]
        cu = [(c, u) for c in outs if s.iscut(c) for u in outs if not s.iscut(u) and s.vec(u) == s.vec(c)]
        if len(cu) != 1: return None
        c, u = cu[0]; ct = lambda v: s.kinds[v] == P.CTQ
        v, p = s.vtx, s.pair
        if (v[c] == v[p[u]] and ct(v[c])) or (v[u] == v[p[c]] and ct(v[u])): return {c: 'cut', u: 'prop'}
        return None
    def shape(s):                                                         # [GE.E27g], DIS
        n = s.loops; e = np.eye(n, dtype=int)
        cand = [e[j] for j in range(n)] + [x for j in range(n) for k in range(j + 1, n) for x in (e[j] - e[k], e[j] + e[k])]
        T = np.array([s.lc[h] for h in s.R if s.at(h)]).reshape(-1, n)
        ok = [tuple(int(x) for x in c) for c in cand if not (T @ c).any()]
        if len(ok) == 1: return ('one', ok[0])
        return ('tree',) if not ok and np.linalg.matrix_rank(T) == n else ('other',)
    def branch(s):                                                        # [G.37.E33]
        if s.ext_ins() or s.onshell():
            r = s.struck()
            return 'cutct' if not s.ext_ins() and r and len(s.cuts) == 1 and s.shape()[0] == 'tree' else 'zero'
        sh = s.shape()[0]
        if len(s.cuts) == 1: return {'tree': 'end-tree', 'one': 'end-loop', 'other': 'zero'}[sh]
        return 'twobody' if len(s.cuts) == 2 and sh == 'one' else 'zero'

class Term:
    """Data shared by a graph and its reversal: kinematics, loop momenta, substitutions, K marks, split."""
    def __init__(t, g, rng, br, z, K=None, sub=False, dreg=False):
        t.g, t.Q, t.z, t.K, t.eta = g, 1.3, z, K, 0. if not sub and br in ('twobody', 'cutct', 'end-tree') else .37
        t.q = LCv(-z, t.Q ** 2 / (2 * z)); t.P = NB
        hL = next(h for h in g.R if g.at(h) and g.left(g.pair[h]))
        k = next(j for j in range(g.loops) if abs(g.lc[hL][j]) == 1)
        L = np.zeros((g.loops, 4)); L[k] = (t.P - g.qc[hL] * t.q) / g.lc[hL][k]
        sh = g.shape(); c = np.array(sh[1] if sh[0] == 'one' else [0] * g.loops)
        t.vs = t.ls = None
        if sh[0] == 'one':
            rho = rng.uniform(.3, 1.2)
            if br == 'twobody':
                h = g.cuts[0]; y = rng.uniform(.2, .8); p0 = t.lin(g, h, L); sl = np.dot(g.lc[h], c)
                rho = (t.Q ** 2 * (1 - z) / z * y * (1 - y)) ** .5
                pp = y * (1 - z); l = LCv((pp - p0[0]) / sl, (rho ** 2 / (2 * pp) - p0[1]) / sl, rho)
            else: l = LCv(rng.uniform(-1, 1), rng.uniform(-1, 1), rho)
            L = L + np.outer(c, l)
            if br == 'twobody':
                assert all(abs(dot(t.lin(g, h, L), t.lin(g, h, L))) < 1e-9 for h in g.cuts)
        t.L, t.dir, t.lsq = L, (c if dreg else 0 * c), (-.83 if dreg else 0.)
        if sub:   # random collinear projections (plus only), one per vertex and one per line
            t.vs = [rng.random() < .5 for _ in range(g.nV)]
            r = {h: rng.random() < .5 for h in g.R}; t.ls = [r[min(h, g.pair[h])] for h in g.R]
    def lin(t, g, h, L): return sum((g.lc[h][j] * L[j] for j in range(g.loops)), np.zeros(4)) + g.qc[h] * t.q
    def proj(t, on): return t.L * np.array([1, 0, 0, 0]) if on else t.L
    def prop(t, g, h): return t.lin(g, h, t.proj(t.ls and t.ls[h]))
    def vmom(t, g, h): return t.lin(g, h, t.proj(t.vs and t.vs[g.vtx[h]]))
    def lt(t, g, h): return 0 if t.ls and t.ls[h] else int(np.dot(g.lc[h], t.dir))
    def vlt(t, g, h): return 0 if t.vs and t.vs[g.vtx[h]] else int(np.dot(g.lc[h], t.dir))
    def sq(t, g, h): p = t.prop(g, h); return dot(p, p) + t.lt(g, h) ** 2 * t.lsq

conj = lambda left, c: c if left else np.conj(c)
def line(t, g, h, res, wrong):                                            # [GE.E22]
    left = g.left(h); hi = g.pair[h]; mom = lambda k: [(1, (V(t.prop(g, k)),)), (t.lt(g, k), (('l',),))]
    if g.tgt(h): return ONE
    if g.iscut(h):
        if res.get(h) == 'cut': return fsmul((1 if left else -1) if wrong != 'rescut' else 1, ONE)
        return mom(h if left or wrong == 'cut' else hi)
    if res.get(h) == 'prop': return fsmul(conj(left, 1j), ONE)
    f = conj(left, 1j) / (t.sq(g, h) + (1 if left else -1) * 1j * t.eta)
    return fsmul(f, mom(hi if wrong == 'oneline' and h == min(x for x in g.R if g.isout(x) and not g.tgt(x) and not g.iscut(x)) else h))
def gluon(t, g, h):                                                       # [GE.E23a], gaugeParam = 1
    hp, left = g.pair[h], g.left(h); lab = ('i', h)
    s = -1 if g.iscut(h) else conj(left, -1j) / (t.sq(g, h) + (1 if left else -1) * 1j * t.eta)
    vl = lambda k: [(1, (V(t.vmom(g, k)),)), (t.vlt(g, k), (('l',),))]
    n = [(1, (V(N),))]
    if t.K == 'near': return [(s / dot(N, t.vmom(g, h)), vl(h), n)]
    if t.K == 'far': return [(s / dot(N, t.vmom(g, hp)), n, fsmul(-1, fsmul(-1, vl(hp))))]
    return [(s, [(1, (lab,))], [(1, (lab,))])]
def vertex(t, g, ho, ch, wrong):                                          # [GE.E24c], [GE.E24i]
    v = g.vtx[ho]; left, k = g.sides[v], g.kinds[v]
    if k in (P.CUR, P.CTC): return [(conj(left, 1j), (('i', g.nH),))]
    if k == P.CTQ: return fsmul(conj(left, 1j) * (-1 if wrong == 'ctq' else 1), [(1, (V(t.vmom(g, ho)),)), (t.vlt(g, ho), (('l',),))])
    hg = next(h for h in g.R if g.vtx[h] == v and g.fld[h] == 'g')
    r = min(hg, g.pair[hg]); return fsmul(conj(left, 1j * 4 * pi), ch[r][0 if r == hg else 1])
def words(t, g, res, wrong=None):
    hs = g.chain(); out = []
    for cs in itertools.product(*[gluon(t, g, h) for h in g.greps]):
        ch = {h: c[1:] for h, c in zip(g.greps, cs)}
        el = [x for ho in reversed(hs[1:]) for x in (line(t, g, ho, res, wrong), vertex(t, g, ho, ch, wrong))] + [line(t, g, hs[0], res, wrong)]
        out += fsmul(np.prod([c[0] for c in cs]) if cs else 1, prod(el))
    return hs, out
def colour(g, hs):                                                        # [GE.E25] with the density's delta/3
    rep = lambda h: min(h, g.pair[h]); ops = []
    for v, k in enumerate(g.kinds):
        if k == P.T: continue
        o = next(h for h in g.R if g.vtx[h] == v and g.fld[h][0] == 'q'); i = next(h for h in g.R if g.vtx[h] == v and g.fld[h][0] == 'Q')
        if k == P.QQG: ops += [TA, [rep(next(h for h in g.R if g.vtx[h] == v and g.fld[h] == 'g')), rep(o), rep(i)]]
        else: ops += [np.eye(3), [rep(o), rep(i)]]
    ops += [np.eye(3) / 3, [rep(hs[0]), rep(hs[-1])]]
    return np.einsum(*ops, [])
def subP(ts, g, p): return [(c, tuple(V(p) if a == ('i', g.nH) else a for a in w)) for c, w in ts]
def split(d, p, q, Q, i):                                                 # [GE.E23b]
    pq = dot(p, q); p2 = dot(p, p) + pq ** 2 / Q ** 2
    return (1 / (d - 2), 1 / ((d - 2) * p2)) if i == 1 else (pq / ((d - 2) * p2), pq * (d - 1) / ((d - 2) * p2 ** 2))
def size(ts, lsq, d):                                                     # sum of the norms of the words, for the zero test
    f = lambda a: np.abs(slash(a[1])).max() if a[0] == 'v' else max(1, abs(lsq / (d - 2)) ** .5) if a[0] == 'l' else 1
    return sum(abs(c) * np.prod([f(a) for a in w]) for c, w in ts)
def numerator(t, g, d, res, wrong=None):                                  # [G.37.E28] without label, charge, 1/(4 pi)
    hs, ts = words(t, g, res, wrong)
    A, B = flatmat(ts, d, t.lsq), flatmat(subP(ts, g, t.P), d, t.lsq)
    f = (-1) ** g.sign() * colour(g, hs) * slash(t.P) / 2
    sz = size(ts, t.lsq, d) + size(subP(ts, g, t.P), t.lsq, d)
    return [np.trace(f @ (-a * A + b * B)) for a, b in (split(d, t.P, t.q, t.Q, i) for i in (1, 2))], sz

def name(g):
    k = g.kinds; cq = [h for h in g.cuts if P.isq(g.fld[h])]; b = g.branch()
    side = lambda x: 'left' if g.sides[k.index(x)] else 'right'
    if P.CTC in k: return 'ctCurrent ' + side(P.CTC)
    if P.CTQ in k: return ('ctQuark cut line ' if b == 'cutct' else 'ctQuark other ') + side(P.CTQ)
    if g.chain() is None: return 'off chain'
    if len(g.cuts) == 1: return ('vertex ' if b == 'end-loop' else 'one cut, zero ') + ('left' if g.sides[k.index(P.QQG)] else 'right')
    hg = g.greps[0]; adj = []
    for h in (hg, g.pair[hg]):
        v = g.vtx[h]; adj.append((g.sides[v], any(g.vtx[x] == v and g.tgt(x) for x in g.R)))
    d = dict(adj)
    if len(d) < 2 or len(g.cuts) != 2: return 'cuts %d' % len(g.cuts)
    return {(1, 1): 'ladder', (0, 0): 'struck line', (1, 0): 'interference a', (0, 1): 'interference b'}[(int(d[True]), int(d[False]))]

def main():
    seed = 268; rng = random.Random(seed); fails = []
    def check(ok, msg):
        if not ok: fails.append(msg)
    CC = lambda g: P.transform(g, False, True)
    quarkG = []
    for k in (0, 2):
        gs = {c: g for c, g in P.enumerate_graphs(k, True).items() if not P.leg_correction(g)}
        def legs(g): return sorted((f if v == 0 else h, g.sides[w if v == 0 else v]) for (v, f), (w, h) in g.edges if 0 in (v, w))
        isq = lambda g, a: len(legs(g)) == 2 and any(legs(g) == sorted([(a + str(f), True), (P.dual(a + str(f)), False)]) for f in P.flavours(g.edges))
        Q = {c for c, g in gs.items() if isq(g, 'q')}; A = {c for c, g in gs.items() if isq(g, 'Q')}
        R = {c: P.canon(CC(g)) for c, g in gs.items()}
        check(set(R.values()) == set(gs) and all(R[R[c]] == c for c in gs), 'involution k=%d' % k)
        check({R[c] for c in Q} == A and not Q & A, 'exchange k=%d' % k)
        check(all(P.aut(gs[c]) == P.aut(gs[R[c]]) for c in gs), 'aut k=%d' % k)
        print('g_s^%d: %d kept classes, quark target %d, antiquark target %d, both %d' % (k, len(gs), len(Q), len(A), len(Q & A)))
        if k == 2: quarkG = [gs[c] for c in sorted(Q, key=str)]
    ds = [4 - 2 * e for e in (.3 + .2j, -.41 + .07j, .013 - .3j)]
    stat, worst, seen, sg = Counter(), Counter(), {}, Counter(); ctl = Counter(); nz = Counter(); zt = Counter(); wT = 0.
    for G in quarkG:
        rg = lambda g: sorted(map(sorted, P.regions(g)))
        check(rg(G) == rg(CC(G)), 'regions'); U = {v for A in P.regions(G) for v in A}
        for lab in range(3):
            vp, vtx, fld, pair, kinds, sides = P.labelled(G, rng)
            g = Lab(vtx, fld, pair, kinds, sides, {vp[v] for v in U}); r = g.rev(); nm = name(g)
            check((g.lc, g.qc, g.chords, g.cuts, g.shape(), g.branch()) == (r.lc, r.qc, r.chords, r.cuts, r.shape(), r.branch()), 'data ' + nm)
            check((g.chain() is None) == (r.chain() is None), 'chain ' + nm)
            br = g.branch()
            if lab == 0: stat[nm, br, len(g.cuts)] += 1
            if g.chain() is None or br == 'zero': continue
            check([g.pair[h] for h in reversed(g.chain())] == r.chain(), 'chain order'); check(g.sign() == r.sign(), 'sign ' + nm); sg[g.sign()] += 1
            rq, rr = (g.struck(), r.struck()) if br == 'cutct' else ({}, {})
            opts = [('plain', {})]
            if g.greps: opts += [('K near', dict(K='near')), ('K far', dict(K='far')), ('K near+sub', dict(K='near', sub=True)), ('K far+sub', dict(K='far', sub=True))]
            opts += [('sub', dict(sub=True)), ('dreg', dict(dreg=True))]
            for (o, kw), pt in itertools.product(opts, range(2)):
                t = Term(g, rng, br, rng.uniform(.25, .75), **kw)
                for d in ds:
                    (a, sa), (b, sb) = numerator(t, g, d, rq), numerator(t, r, d, rr)
                    for i in (0, 1):
                        m = max(abs(a[i]), abs(b[i])); small = m < 1e-12 * max(sa, sb)
                        e = 0 if small else abs(a[i] - b[i]) / m
                        worst[o] = max(worst[o], e); check(e < 1e-9, '%s %s F%d %.2e' % (nm, o, i + 1, e))
                        nz[o, not small] += 1
                        if o == 'plain' and not small: seen[nm] = max(seen.get(nm, 0), m)
                if o == 'plain':
                    for w in ('cut', 'oneline', 'ctq', 'rescut'):
                        x = numerator(t, r, ds[0], rr, w)[0]; a = numerator(t, g, ds[0], rq)[0]
                        if max(abs(x[i] - a[i]) / max(abs(x[i]), abs(a[i]), 1e-300) for i in (0, 1)) > 1e-3: ctl[w] += 1
                    if pt == 0 and lab == 0:
                        for x, res in ((g, rq), (r, rr)):
                            _, ts = words(t, x, res)
                            for u, dd, gg in itertools.product((ts, subP(ts, x, t.P)), (4, 6), (None,)):
                                gm = G4 if dd == 4 else G6
                                e1 = np.trace(slash(t.P) @ flatmat(u, dd, 0)); e2 = np.trace(slash(t.P, gm) @ explicit(u, gm)) * 4 / len(gm[0])
                                m = max(abs(e1), abs(e2)); zt[m >= 1e-12 * size(u, 0, dd)] += 1; e = abs(e1 - e2) / m if m >= 1e-12 * size(u, 0, dd) else 0
                                wT = max(wT, e); check(e < 1e-9, 'explicit %s d=%d %.1e' % (nm, dd, e))
    print('quark-target classes (type, branch, cut lines): count'); [print('  ', k, v) for k, v in sorted(stat.items(), key=str)]
    print('sign exponents seen', dict(sg)); print('largest |F| per nonzero type', {k: float('%.3g' % v) for k, v in seen.items()})
    print('worst relative difference', {k: float('%.1e' % v) for k, v in worst.items()}); print('comparisons nonzero / zero', {o: (nz[o, True], nz[o, False]) for o in worst})
    print('reduction against explicit matrices %.1e, nonzero %d, zero %d' % (wT, zt[True], zt[False]))
    print('controls: mismatches found', dict(ctl))
    for w in ('cut', 'oneline', 'ctq', 'rescut'): check(ctl[w] > 0, 'control ' + w)
    for x in ('ladder', 'interference a', 'interference b', 'struck line', 'vertex left', 'vertex right', 'ctCurrent left', 'ctCurrent right',
              'ctQuark cut line left', 'ctQuark cut line right'): check(x in seen, 'no nonzero value: ' + x)
    print('FAIL %d: %s' % (len(fails), Counter(fails).most_common(12)) if fails else 'PASS'); return bool(fails)

if __name__ == '__main__':
    sys.exit(main())
