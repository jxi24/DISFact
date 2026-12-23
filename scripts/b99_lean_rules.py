#!/usr/bin/env python3
"""B99 (A), check 2: second, independent transliteration of the Lean evaluator, compared with b99_options_check.py.

Run: python3 -B scripts/b99_lean_rules.py.  It does not run Lean and proves nothing.  Each function names the Lean
definition it copies (GE = DISFact/Graphs/GraphExpr.lean, AP = DISFact/Regions/Approximator.lean).  The graph is data
(vertices, half-edges, sides); tree, chords, routing, solve loops, hard cut are computed as in Lean.
Simplifications: photon weight -g only (no P P term), blob gamma^- phi with one flavour, colour and charges dropped,
eta -> 0 by residues ([LF.27j], one free loop), the index sums done as Dirac traces.
mode "plus" = evaluator on main; mode "minus" = option (A) ([GE.E15] with plus and minus exchanged in the solve).
"""
import math, itertools
import numpy as np
import b99_options_check as O
from b99_options_check import GP, GM, GT, PAIR, phi

def sl(v): return v[0] * GM + v[1] * GP - v[2] * GT[0] - v[3] * GT[1]     # cvec + D4.gamma, GE:1840
def dot(a, b): return a[0] * b[1] + a[1] * b[0] - a[2] * b[2] - a[3] * b[3]
I4 = np.eye(4).astype(complex)

def sublists_len(n, l):                                        # List.sublistsLen, same order
    if n == 0: return [[]]
    return sublists_len(n, l[1:]) + [[l[0]] + x for x in sublists_len(n - 1, l[1:])] if l else []
def pick_solve(rows, loops, greedy):
    """[GE.E14g] (B106 (A)): greedy list if its cut matrix is invertible, else the first invertible candidate, else greedy.
    rows: loop coefficients of the cut lines; loops: the loops without the eikonal-cut loop."""
    ok = lambda l: len(l) == len(rows) and abs(np.linalg.det(np.array([[r[j] for j in l] for r in rows], float).reshape(len(l), len(l)))) > .5
    return greedy if ok(greedy) else next((l for l in sublists_len(len(rows), loops) if ok(l)), greedy)

class G:                                                       # CutGraph: g and side
    quark_first = False                                        # True: the routing of B94 item 4 (A), b94_routing_check.py
    new_solve = True                                           # False: the greedy solve loops, before B106 (A)
    def __init__(s, kinds, hes, pairs, side, A):
        """kinds[v] in 'T','ph','g'; hes[h] = (vertex, field) with field 'q' (outgoing quark), 'Q', 'g'."""
        s.kinds, s.hes, s.side, s.A = kinds, hes, side, A
        s.pair = {}
        for a, b in pairs: s.pair[a] = b; s.pair[b] = a
        s.nV, s.nH = len(kinds), len(hes); s.loops = s.nH // 2 - s.nV + 1
        s.vtx = [h[0] for h in hes]; s.field = [h[1] for h in hes]
        s.build()
    def tgt(s, h): return s.kinds[s.vtx[h]] == 'T'
    def atT(s, h): return s.tgt(h) or s.tgt(s.pair[h])
    def cut(s, h): return not s.atT(h) and s.side[s.vtx[h]] != s.side[s.vtx[s.pair[h]]]            # GE:135 isCut
    def step(s, ok, vis):                                      # GE:123 bfsStep
        vis = dict(vis)
        for h in range(s.nH):
            if ok(h) and s.vtx[h] not in vis and s.vtx[s.pair[h]] in vis: vis[s.vtx[h]] = h
        return vis
    def bfs(s, ok, vis):                                       # GE:151 bfsFrom, nV sweeps
        for _ in range(s.nV): vis = s.step(ok, vis)
        return vis
    def path(s, up, u):                                        # GE:241 path / GE:206 qTreePath
        r = [u]
        while up.get(u) is not None and len(r) <= s.nV: u = s.vtx[s.pair[up[u]]]; r.append(u)
        return r
    def flow(s, up, src):                                      # GE:254-268 subLoop/loopCoeff, GE:217-281 subQ/qCoeff
        """momentum out of vtx h: sum over the subtree of the sources src[u]."""
        sub = {v: sum((src[u] for u in range(s.nV) if v in s.path(up, u)), start=0 * src[0]) for v in range(s.nV)}
        def c(h):
            if up.get(s.vtx[h]) == h: return sub[s.vtx[h]]
            p = s.pair[h]
            return -sub[s.vtx[p]] if up.get(s.vtx[p]) == p else None
        return c
    def build(s):
        root = {min(v for v in range(s.nV) if s.kinds[v] == 'ph'): None}                            # GE:144 isRoot
        seed = s.bfs(lambda h: not s.atT(h) and s.field[h] in 'qQ', root) if s.quark_first else root  # B94 item 4 (A)
        up = s.bfs(lambda h: True, s.bfs(lambda h: not s.atT(h), seed))                             # GE:177-191 bfsSeed, bfs
        tree = {h for h in up.values() if h is not None}
        s.chords = [h for h in range(s.nH) if h < s.pair[h] and h not in tree and s.pair[h] not in tree]   # GE:233
        assert len(s.chords) == s.loops
        cc = lambda h: np.array([1 if c == h else -1 if c == s.pair[h] else 0 for c in s.chords])   # GE:248 chordCoeff
        src = [-sum((cc(h) for h in range(s.nH) if s.vtx[h] == u), start=np.zeros(s.loops, int)) for u in range(s.nV)]
        f = s.flow(up, src); s.lc = [f(h) if f(h) is not None else cc(h) for h in range(s.nH)]
        S = s.A                                                # routing avoids regionUnion (vertices)
        qup = s.bfs(lambda h: s.vtx[h] not in S and s.vtx[s.pair[h]] not in S, root)
        qs = [(1 if s.side[v] else -1) if s.kinds[v] == 'ph' else 0 for v in range(s.nV)]           # qSource [GE.5]
        fq = s.flow(qup, [np.array(x) for x in qs]); s.qc = [int(fq(h)) if fq(h) is not None else 0 for h in range(s.nH)]
        for v in range(s.nV):                                  # GE:287 Checks
            assert not sum((s.lc[h] for h in range(s.nH) if s.vtx[h] == v), start=np.zeros(s.loops, int)).any()
            assert sum(s.qc[h] for h in range(s.nH) if s.vtx[h] == v) == qs[v]
        s.reps = [h for h in range(s.nH) if s.cut(h) and s.side[s.vtx[h]]]                          # GE:1920 cutReps
        def coord(h): return next((j for j in range(s.loops) if s.lc[h][j] and s.chords[j] in (h, s.pair[h])), None)  # GE:1927
        taken = [c for c in map(coord, s.reps) if c is not None]; acc = []                          # GE:1934-1955
        for h in s.reps:
            j = coord(h)
            if j is None: j = next((j for j in range(s.loops) if s.lc[h][j] and j not in acc and j not in taken), None)
            if j is not None and j not in acc: acc.append(j)
        s.greedy = acc
        s.solve = pick_solve([s.lc[h] for h in s.reps], [j for j in range(s.loops)], acc) if s.new_solve else acc   # [GE.E14g], B106 (A)
        s.tgtLoop = [any(s.tgt(h) and s.lc[h][j] for h in range(s.nH)) for j in range(s.loops)]     # GE:2016
        s.free = [j for j in range(s.loops) if j not in s.solve]

ONE, COL, ZERO = (1, 1, 1), (1, 0, 0), (0, 0, 0)
class Term:                                                    # GE:1691 Term.base
    def __init__(s, g):
        s.g = g; id_ = [[ONE if i == j else ZERO for j in range(g.loops)] for i in range(g.loops)]
        s.lsub = [id_] * g.nH; s.kglu = set(); s.pairs = None; s.hard = None; s.res = {}
    def approx(s, A):                                          # AP:204 approxTerm = addPair . kGluonsExcept . onShellHard . momProj
        g = s.g; t = Term(g); t.res = dict(s.res); n = g.loops
        att = [h for h in range(g.nH) if g.vtx[h] not in A and g.vtx[g.pair[h]] in A]               # hardAttach: H ends
        inf = [any(g.lc[h][j] for h in att) for j in range(n)]                                      # AP:63 inflowLoops
        hs = [[(COL if inf[i] else ONE) if i == j else ZERO for j in range(n)] for i in range(n)]   # AP:71 hardSub
        comp = lambda a, b: [[tuple(sum(a[i][m][c] * b[m][j][c] for m in range(n)) for c in range(3)) for j in range(n)] for i in range(n)]
        t.lsub = [comp(hs, s.lsub[h]) if g.vtx[h] not in A and g.vtx[g.pair[h]] not in A else s.lsub[h] for h in range(g.nH)]  # AP:80
        t.kglu = s.kglu | {h for h in att if g.field[h] == 'g'}                                     # AP:92
        end = lambda side: [g.pair[h] for h in att if g.field[h] != 'g' and (g.side[g.vtx[h]] == side)]
        t.pairs = s.pairs or (end(True) + end(False))                                               # AP:114 addPair
        t.hard = g.solve[0] if len(g.reps) == 1 else next(j for j in range(n) if g.tgtLoop[j])      # AP:148 targetLoop
        return t
    def mom(s, h, L, sub=True):                                # GE:1483 lineMomentum, GE:1732 propMom
        g = s.g; q = s.q
        if sub: L = [[sum(s.lsub[h][i][m][min(c, 2)] * L[m][c] for m in range(g.loops)) for c in range(4)] for i in range(g.loops)]
        return [sum(int(g.lc[h][j]) * L[j][c] for j in range(g.loops)) + g.qc[h] * q[c] for c in range(4)]
    def struck(s):                                             # GE:4083 struckLines, GE:4113 struckSE
        g = s.g; outs = [h for h in range(g.nH) if g.field[h] == 'q' and not g.atT(h)]
        prs = [(c, u) for c in outs if g.cut(c) for u in outs if not g.cut(u) and g.qc[u] == g.qc[c] and (g.lc[u] == g.lc[c]).all()]
        if len(prs) != 1: return None
        c, u = prs[0]; v, p = g.vtx, g.pair
        cand = [(x, y) for x in range(g.nH) for y in range(g.nH) if g.field[x] == 'q' and g.field[y] == 'g' and not g.cut(x) and not g.cut(y)
                and v[y] == v[x] and v[p[y]] == v[p[x]] and ((v[p[u]] == v[x] and v[c] == v[p[x]]) or (v[p[c]] == v[x] and v[u] == v[p[x]]))]
        if len(cand) != 1: return None
        t = Term(g); t.__dict__.update({k: w for k, w in s.__dict__.items()}); t.res = {c: 'cut', u: 'prop', cand[0][0]: ('num', cand[0][1])}
        return t

def chain(t, L):
    """GE:2543 preIntegrand without 1/(den +- i eta) of the uncut lines: numerator trace."""
    g = t.g; tr = 0
    quark = []                                                 # quark lines along the flow: T -> ... -> T
    ho = next(h for h in range(g.nH) if g.field[h] == 'q' and g.tgt(h))
    while True:
        quark.append(ho); v = g.vtx[g.pair[ho]]
        if g.kinds[v] == 'T': break
        ho = next(h for h in range(g.nH) if g.vtx[h] == v and g.field[h] == 'q')
    def line(ho):                                              # GE:2158 quarkLineMat (numerator)
        if g.atT(ho): return I4
        left = g.side[g.vtx[ho]]; r = t.res.get(ho); i = 1j if left else -1j
        if g.cut(ho): return (1 if left else -1) * I4 if r == 'cut' else sl(t.mom(ho if left else g.pair[ho], L))
        if r == 'prop': return i * I4
        return i * sl(t.mom(r[1] if r else ho, L))
    gl = [h for h in range(g.nH) if g.field[h] == 'g' and h < g.pair[h]]; assert len(gl) <= 1
    opts = [(1, None, None)]
    if gl:                                                     # GE:2193 gluonLineNum
        h = gl[0]; h2 = g.pair[h]; cut = g.cut(h); left = g.side[g.vtx[h]]; pre = -1 if cut else (-1j if left else 1j)
        if h in t.kglu or h2 in t.kglu:
            m = h if h in t.kglu else h2; k = t.mom(m, L); opts = [(pre / k[0], sl(k), GP) if m == h else (pre / k[0], GP, sl(k))]
        else: opts = [(pre * e, x, y) for x, y, e in PAIR]
    A0 = GM                                                    # blob gamma^- (phi outside)
    for (cg, m1, m2), (a, b, e) in itertools.product(opts, PAIR):
        ph = iter((a, b)); M = A0; seg = {}                    # matrix product against the flow
        def proj(X): return GM / 2 * np.trace(GP @ X) / 2      # GE:2280 quarkPairFactor
        mats = []
        for n, ho in enumerate(quark):
            mats.append(('l', ho, line(ho)))
            v = g.vtx[g.pair[ho]]
            if g.kinds[v] != 'T':
                i = 1j if g.side[v] else -1j                   # lineRule, sideConj
                mats.append(('v', v, i * (next(ph) if g.kinds[v] == 'ph' else m1 if gl and g.vtx[gl[0]] == v else m2)))
        if t.pairs:                                            # A block: from the right interface line round the target to the left one
            idx = [i for i, x in enumerate(mats) if x[0] == 'l' and (x[1] in t.pairs or g.pair[x[1]] in t.pairs)]
            i0, i1 = idx[0], idx[-1]
            X = GM
            for x in mats[:i0 + 1]: X = x[2] @ X
            for x in reversed(mats[i1:]): X = X @ x[2]
            M = proj(X); body = mats[i0 + 1:i1]
        else: body = mats
        for x in body: M = x[2] @ M
        tr = tr + cg * e * np.trace(M)
    return tr

cutF = lambda p: math.pi / p if p > 0 else 0.0                 # LF.cutFactor [LF.10]
def value(t, l, q, km_blob, mode):
    """[GE.E15] termEvalAt at eta -> 0, without (2 pi)^(-4 loops) and the label factor.  l[j] = (coordinate, x, y);
    mode "plus": coordinate = l^+; mode "minus": coordinate = l^-.  f = component index of the solved/free one."""
    g = t.g; t.q = q; c, f = (0, 1) if mode == "plus" else (1, 0)
    def vec(cc, ff, T): v = [0, 0, *T]; v[c] = cc; v[f] = ff; return v
    pc = [t.mom(h, [vec(x[0], 0, x[1:]) for x in l], False) for h in g.reps]
    A = np.array([[g.lc[h][j] for j in g.solve] for h in g.reps], float)                            # GE:2590 cutMat
    if len(g.solve) < len(g.reps) or np.linalg.det(A) == 0: return 0.0
    hc = None
    if t.hard is not None:                                     # GE:2625 hardCut
        k = t.hard; e = lambda x: [vec(0, 0, (0, 0)) if j != k or not x else [1, 0, 0, 0] for j in range(g.loops)]
        al = {i: t.mom(h, e(1))[0] - t.mom(h, e(0))[0] for i, h in enumerate(g.reps)}               # GE:1911 plusCoeff
        nz = [i for i in al if al[i]]
        if len(nz) != 1 or any(g.lc[h][k] for i, h in enumerate(g.reps) if i != nz[0]): return 0.0
        hc = nz[0]
    jac = 1 / abs(np.linalg.det(A))                            # GE:2646 cutJac
    for i, h in enumerate(g.reps):
        if i != hc: jac *= cutF(pc[i][c])
    if jac == 0: return 0.0
    def full(m):                                               # GE:2599-2619 cutSolve/assembleD, GE:2689 hardMap
        L = [vec(x[0], 0 if j in g.solve else m, x[1:]) for j, x in enumerate(l)]
        on = [(p[2] ** 2 + p[3] ** 2) / (2 * p[c]) for p in pc]
        rhs = [on[i] - t.mom(h, L, False)[f] for i, h in enumerate(g.reps)]
        if hc is not None and mode == "minus": rhs[hc] = 0.0   # not used: loop k's plus component is k-hat^+
        s = np.linalg.solve(A, np.array(rhs))
        for i, j in enumerate(g.solve): L[j][f] = s[i]
        if hc is None: return L, 1.0
        k = t.hard; h = g.reps[hc]; a = g.lc[h][k]; L0 = [list(x) for x in L]; L0[k][0] = 0.0; p0 = t.mom(h, L0)
        khat = ((p0[2] ** 2 + p0[3] ** 2) / (2 * p0[1]) - p0[0]) / al[hc]
        w = abs(a) * math.pi * (1 if p0[1] > 0 else 0) / (abs(al[hc]) * abs(p0[1]))
        if mode == "plus":                                     # GE:2655 cutSlope
            v = np.linalg.solve(A, np.array([(on[i] / pc[i][0]) * -g.lc[g.reps[i]][k] for i in range(len(g.reps))]))
            w *= abs(v[g.solve.index(k)])
        L[k][0] = khat; return L, w
    blob = next(h for h in range(g.nH) if g.field[h] == 'q' and g.tgt(h))
    def F(L):
        p = t.mom(blob, L, False); return phi(p[0].real if isinstance(p[0], complex) else p[0], np.real(p[1]), (np.real(p[2]), np.real(p[3])))
    dens = [h for h in range(g.nH) if h < g.pair[h] and not g.atT(h) and not g.cut(h) and t.res.get(h) != 'prop' and t.res.get(g.pair[h]) != 'prop']
    if not g.free:
        L, w = full(0.0); r = jac * w * F(L) * chain(t, L)
        for h in dens: r /= dot(t.mom(h, L), t.mom(h, L))
        return complex(r)
    D = []                                                     # [LF.27a]: upper residues, one free loop
    for h in dens:
        s = lambda m: dot(t.mom(h, full(m)[0]), t.mom(h, full(m)[0]))
        b = s(0.0); a = s(1.0) - b; D.append((a, b, 1 if g.side[g.vtx[h]] else -1))
    xs = [0.7, -1.3, 2.1, -2.9]; ys = [chain(t, full(x)[0]) for x in xs]; P = np.polyfit(xs, np.array(ys, complex), 3)
    tot = 0.0; w = full(0.0)
    big = max(abs(a) for a, _, _ in D)
    for i, (a, b, s) in enumerate(D):
        if abs(a) < 1e-13 * big or -s / a < 0: continue        # pole at m = (-b - i s eta)/a: upper iff -s/a > 0
        m = -b / a; r = np.polyval(P, m) / a
        for j, (a2, b2, _) in enumerate(D):
            if j != i: r /= a2 * m + b2
        tot += 2j * math.pi * r
    return complex(tot * jac * w[1] * F(w[0]))

# ---- the six orderings used; half-edges are listed along the flow, gluon last; `perm` relabels them
def graph(o, side, perm=None, vperm=None):
    """o: position of the two gluon ends among the flow vertices; photon vertices are 'p' (enters q) and 'y'."""
    seq = {"struck": "PggP", "vertex": "gPgP", "rung": "gPPg"}[o]          # flow order of the four vertices, T = 4
    A = {"struck": {4}, "vertex": {4, 0}, "rung": {4, 0, 3}}[o]
    kinds = ['ph' if c == 'P' else 'g' for c in seq] + ['T']; hes = []; pairs = []
    for a, b in ((4, 0), (0, 1), (1, 2), (2, 3), (3, 4)): pairs.append((len(hes), len(hes) + 1)); hes += [(a, 'q'), (b, 'Q')]
    gv = [i for i, c in enumerate(seq) if c == 'g']; pairs.append((len(hes), len(hes) + 1)); hes += [(gv[0], 'g'), (gv[1], 'g')]
    side = list(side) + [True]; vp = vperm or list(range(5)); hp = perm or list(range(12))
    K = [None] * 5; S = [None] * 5; H = [None] * 12
    for v in range(5): K[vp[v]] = kinds[v]; S[vp[v]] = side[v]
    for h in range(12): H[hp[h]] = (vp[hes[h][0]], hes[h][1])
    g = G(K, H, [(hp[a], hp[b]) for a, b in pairs], S, {vp[a] for a in A}); g.names = {hp[h]: h for h in range(12)}
    g.As = [{vp[4]}] + ([{vp[a] for a in A}] if len(A) > 1 else []); return g

def coords(g, o, k, l, qf):
    """loop coordinates at physical k (T -> first vertex) and gluon l; qf = q's coordinate; a chord may carry qc q, which is not in l_j."""
    P = [k[0] + qf, k[1], k[2]]; sb = lambda a, b: [x - y for x, y in zip(a, b)]
    seg = {"struck": [k, P, sb(P, l), P, k], "vertex": [k, sb(k, l), sb(P, l), P, k], "rung": [k, sb(k, l), sb(P, l), sb(k, l), k]}[o] + [l]
    out = []
    for c in g.chords: n = g.names[c]; v = [x * (1 if n % 2 == 0 else -1) for x in seg[n // 2]]; v[0] -= g.qc[c] * qf; out.append(v)
    return out

def terms(g, name):
    t = Term(g)
    if name == "0": return t.approx(g.As[0])
    if name == "C": return t.approx(g.As[1])
    if name == "0C": return t.approx(g.As[1]).approx(g.As[0])
    return t

CUTS = {"struck": {"R": (1, 1, 0, 0), "VR": (1, 0, 0, 0), "VL": (1, 1, 1, 0)}, "vertex": {"R": (1, 1, 0, 0), "V": (1, 1, 1, 0)}, "rung": {"R": (1, 1, 0, 0)}}
def ev(o, cut, name, k, l, q, mode, perm=None, vperm=None):
    g = graph(o, [bool(x) for x in CUTS[o][cut]], perm, vperm); t = terms(g, name); half = 1.0
    if o == "struck" and cut != "R": t = t.struck(); half = 0.5            # GE:4501 struckEval
    return half * value(t, coords(g, o, k, l, q[0 if mode == 'plus' else 1]), q, None, mode)

if __name__ == "__main__":
    K = O.Kin(); q = [float(x) for x in K.q]; rng = np.random.default_rng(3)
    print("routing of the struck graph:"); g = graph("struck", (1, 1, 0, 0)); print("  chords", [g.names[c] for c in g.chords], "solve loops", g.solve)
    for mode in ("plus", "minus"):
        ref = {}; worst = 0; n = 0; arc = {}
        for o in ("struck", "vertex", "rung"):
            for name in ("G", "0") + (("C", "0C") if o != "struck" else ()):
                for c in CUTS[o]:
                    for _ in range(12):
                        lT = rng.normal(size=2) * 1.3
                        if mode == "minus":
                            lm = rng.uniform(-.38, 1.0) * (1 if rng.random() < .5 else 15)
                            if c != "R" and lm < 0 and o == "struck": lm = -lm
                            new = ev(o, c, name, [K.km, *K.kT], [lm, *lT], q, mode).real
                            old = float(O.real(o, name, K, lm, lT) if c == "R" else O.virt(o, name, K, lm, lT) * (.5 if o == "struck" else 1))
                        else:
                            kp = .31 + rng.uniform(0, .5); lp = rng.uniform(.02, .98) * (kp - .3)
                            new = ev(o, c, name, [kp, *K.kT], [lp, *lT], q, mode).real
                            old = float(O.plus_real(o, name, K, kp, lp, lT) if c == "R" else O.plus_virt(o, name, K, kp, lp, lT) * (.5 if o == "struck" else 1))
                        if c != "R" and mode == "plus":        # arc constant: compare differences in l_T, as after F_0
                            l2 = lT * 1.7; ex = float(new + old)
                            new -= ev(o, c, name, [kp, *K.kT], [lp, *l2], q, mode).real
                            old -= float(O.plus_virt(o, name, K, kp, lp, l2) * (.5 if o == "struck" else 1))
                            arc[(o, name, c)] = max(arc.get((o, name, c), 0.0), abs(ex))
                        if abs(old) < 1e-8 and abs(new) < 1e-8: continue
                        r = new / old if old else math.inf; ref.setdefault("x", r); n += 1
                        if abs(r / ref["x"] - 1) > 1e-7: print("   MISMATCH", mode, o, name, c, r / ref["x"], new, old)
                        worst = max(worst, abs(r / ref["x"] - 1))
        print(f"{mode}: {n} nonzero points, one common constant {ref['x']:.6g}, worst relative deviation {worst:.1e}")
        if arc: print("   l_T-independent arc constant present in:", [k for k, x in arc.items() if x > 1e-8], "(removed by F_0 of the uvSub ray)")
    print("T_{T} struck, l_T^2 = 2 y q^- l^+ (mode plus), y = 0.35: value x l_T^4, real and virtual (left + right)")
    for d in (1e-1, 1e-2, 1e-3):
        lT = [.6 * d, .8 * d]; lp = d * d / (2 * .35 * q[1]); k = [.5, *K.kT]
        print(f"   {d:.0e}: R {ev('struck','R','0',k,[lp,*lT],q,'plus').real*d**4: .5e}  V {sum(ev('struck',c,'0',k,[lp,*lT],q,'plus').real for c in ('VL','VR'))*d**4: .5e}")
    print("T_{T}, l^- = 0.35 q^- (mode minus): value x l_T^2, real, virtual, sum; default labels and labels whose chord is the loop quark")
    def swap(a, b, n):
        p = list(range(n)); p[a], p[b] = p[b], p[a]; return p
    for o in ("struck", "vertex"):
        for vp in (None, [3, 1, 2, 0, 4] if o == "struck" else [0, 3, 2, 1, 4]):
            g = graph(o, (1, 1, 0, 0), None, vp)
            for d in (1e-1, 1e-2, 1e-3):
                # approach the T_0 collinear point: coordinates l (gluon chord) or k - l (quark chord)
                quark_chord = any(g.names[c] < 10 and g.names[c] not in (0, 1, 8, 9) for c in g.chords)
                lT = [.6 * d, .8 * d]; km = [K.km, *K.kT]; l = [.35 * q[1], *lT]
                if quark_chord: l = [K.km + (.35 if o == 'vertex' else 1 - .35) * q[1], K.kT[0] - lT[0], K.kT[1] - lT[1]]
                r = ev(o, "R", "0", km, l, q, "minus", None, vp).real * d * d
                v = sum(ev(o, c, "0", km, l, q, "minus", None, vp).real for c in CUTS[o] if c != "R") * d * d
                print(f"   {o} quark chord {quark_chord!s:5} {d:.0e}: {r: .6e} {v: .6e} {r+v: .1e}")
