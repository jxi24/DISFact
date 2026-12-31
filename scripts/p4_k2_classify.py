#!/usr/bin/env python3
"""Classify the cut graphs of [P4] at g_s power k <= 2 (paper-side study, no proof).

Enumerates cut graphs up to relabelling AND flavour renaming from the literal predicates of
DISFact/Graphs/{Graph,CutGraph}.lean ([G.7], [G.8], [G.16], [G.20], [G.21]), their regions from
[RG.5]/[RG.5a], and the scope of the d-dimensional evaluator (GraphExpr.lean [GE.E24], [GE.E24n],
[GE.E24u], [GE.E24g1], [GE.E27g], [GE.E27b], [GE.E32]). DIS region classes are paired with PDF classes
through their collinear content (see `content`).

Usage: python3 scripts/p4_k2_classify.py [k ...] | --contents | --ward | --full-blob-compare   (default 0 1 2; standard library only)
Option --full-blob (with any of the above): drop the corrections on one target leg, see `leg_correction`
(NOTES/design-target-legs.md). A study option: it is not the current [G.20]/[G.21].

Fields: q<f>, Q<f> (antiquark), g, c, C (antighost), e (eikonal). Vertex 0 is the target.
A graph is (kinds, sides, edges), an edge is ((v, field), (w, field)).
"""
import itertools, random, sys
from collections import Counter, defaultdict
from math import factorial

T, CUR, CTC, OP, QQG, GGG, G4, GH, CTQ, CTG, CTGH, EIK = (
    'T cur ctCur op qqg ggg gggg ghost ctQ ctG ctGh eik').split()
POWER = {T: 0, CUR: 0, CTC: 2, OP: 0, QQG: 1, GGG: 1, G4: 2, GH: 1, CTQ: 2, CTG: 2, CTGH: 2, EIK: 1}
# ctQQG, ctGGG, ctGhostG (power >= 3) and ctGGGG (>= 4) cannot occur for k <= 2.
HASF = {CUR, CTC, QQG, CTQ}
PHOTON = {CUR, CTC}


def dual(f):
    return {'q': 'Q' + f[1:], 'Q': 'q' + f[1:], 'g': 'g', 'c': 'C', 'C': 'c', 'e': 'e'}[f[0]]


def isq(f):
    return f[0] in 'qQ'


def signature(kind, fl, op=None):
    if kind in (CUR, CTC, CTQ):
        return ['q%d' % fl, 'Q%d' % fl]
    if kind == QQG:
        return ['q%d' % fl, 'Q%d' % fl, 'g']
    return {GGG: ['g'] * 3, G4: ['g'] * 4, GH: ['c', 'C', 'g'], CTG: ['g'] * 2, CTGH: ['c', 'C'],
            EIK: ['e', 'e', 'g'], OP: [op, 'e']}[kind]


class G:
    def __init__(s, kinds, sides, edges):
        s.kinds, s.sides, s.edges = kinds, sides, edges
        s.n = len(kinds)

    def cut(s, e):
        (v, _), (w, _) = e
        return v != 0 and w != 0 and s.sides[v] != s.sides[w]

    def reach(s, start, ok_edge, ok_v=lambda v: True):
        seen, todo = {start}, [start]
        while todo:
            a = todo.pop()
            for e in s.edges:
                for (v, _), (w, _) in (e, e[::-1]):
                    if v == a and w not in seen and ok_v(w) and ok_edge(e):
                        seen.add(w)
                        todo.append(w)
        return seen


def matchings(hs):
    """All ways to send each half-edge to the target (0) or to a dual half-edge."""
    if not hs:
        yield []
        return
    h, rest = hs[0], hs[1:]
    for m in matchings(rest):
        yield [((0, dual(h[1])), h)] + m
    seen = set()
    for i, h2 in enumerate(rest):
        if h2[1] == dual(h[1]) and h2 not in seen:
            seen.add(h2)
            for m in matchings(rest[:i] + rest[i + 1:]):
                yield [(h, h2)] + m


def rename(edges, vp, fp):
    def fn(f):
        return f[0] + str(fp[int(f[1:])]) if isq(f) else f
    return tuple(sorted(tuple(sorted(((vp[v], fn(f)), (vp[w], fn(g))))) for (v, f), (w, g) in edges))


def vperms(g):
    lab = [(g.kinds[v], g.sides[v]) for v in range(g.n)]
    order = sorted(range(g.n), key=lambda v: (v != 0, lab[v]))
    groups = [list(x) for _, x in itertools.groupby(order, key=lambda v: (v != 0, lab[v]))]
    base = [lab[v] for v in order]
    for ps in itertools.product(*[itertools.permutations(x) for x in groups]):
        seq = [v for p in ps for v in p]
        yield {v: i for i, v in enumerate(seq)}, tuple(base)


def flavours(edges):
    return sorted({int(f[1:]) for e in edges for _, f in e if isq(f)})


def canon(g, flav=True):
    fl = flavours(g.edges)
    fps = [dict(zip(fl, p)) for p in itertools.permutations(range(len(fl)))] if flav else [{f: f for f in fl}]
    return min((base, rename(g.edges, vp, fp)) for vp, base in vperms(g) for fp in fps)


def aut(g):
    """Order of the automorphism group acting on half-edges and vertices ([Q-D2] 1/|Aut|)."""
    idf = {f: f for f in flavours(g.edges)}
    e0 = rename(g.edges, {v: v for v in range(g.n)}, idf)
    n = 0
    for vp, _ in vperms(g):
        inv = {i: v for v, i in vp.items()}
        std = sorted(range(g.n), key=lambda v: (v != 0, (g.kinds[v], g.sides[v])))
        n += rename(g.edges, {v: std[vp[v]] for v in range(g.n)}, idf) == e0
    for e, m in Counter(e0).items():
        n *= factorial(m) * (2 ** m if e[0] == e[1] else 1)
    return n


def transform(g, sides, conj):
    """Hermitian conjugation (sides and conj) and charge conjugation (conj only)."""
    c = dual if conj else (lambda f: f)
    cc = lambda f: c(f) if isq(f) else f
    return G(g.kinds, [s if (i == 0 or not sides) else not s for i, s in enumerate(g.sides)],
             [((v, cc(f)), (w, cc(h))) for (v, f), (w, h) in g.edges])


# ---------------------------------------------------------------- predicates
def connected(g):
    return len(g.reach(0, lambda e: True)) == g.n


def target_sides(g):
    return [g.sides[w] for (v, _), (w, _) in g.edges if v == 0]


FULL_BLOB = False


def leg_correction(g, cut_ok=True, need_leg=True):
    """Candidate full-blob rule: a non-empty connected set X without target, currents, operators or
    eikonal vertices, joined to the target by at least one line, such that at most ONE line leaves X to a
    vertex other than the target.  Returns (X, number of such lines) or None.
    cut_ok=False: the one leaving line must be uncut.  need_leg=False: also tadpoles (no target line)."""
    inner = [v for v in range(1, g.n) if g.kinds[v] not in PHOTON | {OP, EIK}]
    for r in range(1, len(inner) + 1):
        for X in itertools.combinations(inner, r):
            if len(g.reach(X[0], lambda e: True, lambda v: v in X)) < r:
                continue
            leave = [e for e in g.edges if (e[0][0] in X) != (e[1][0] in X)]
            up = [e for e in leave if 0 not in (e[0][0], e[1][0])]
            if len(up) > 1 or (need_leg and len(up) == len(leave)):
                continue
            if not cut_ok and any(g.cut(e) for e in up):
                continue
            return X, len(up)
    return None


def is_dis(g):
    if not connected(g) or len(set(target_sides(g))) < 2:  # target_cut
        return False
    ph = [v for v in range(g.n) if g.kinds[v] in PHOTON]
    got = set()
    for p in ph:
        got |= g.reach(p, lambda e: True, lambda v: v != 0)
    return got >= set(range(1, g.n))  # photon_reach


def wilson_ok(g):
    """[G.21] wilson_reach and wilson_paths."""
    cute = lambda e: g.cut(e) and e[0][1] == 'e'
    if len(g.reach(0, lambda e: not cute(e))) < g.n:
        return False
    eik = [i for i, e in enumerate(g.edges) if e[0][1] == 'e']
    used, stops = set(), 0
    for v in range(g.n):
        if g.kinds[v] != OP:
            continue
        at, came = v, None
        while True:
            nxt = [i for i in eik if i != came and any(x[0] == at for x in g.edges[i])]
            if len(nxt) != 1:
                return False
            i = nxt[0]
            used.add(i)
            e = g.edges[i]
            if cute(e):
                stops += 1
                break
            w = e[1][0] if e[0][0] == at else e[0][0]
            if g.kinds[w] != EIK or w == at:
                return False
            at, came = w, i
    return used == set(eik) and stops == 2


def multisets(k, dis):
    kinds = [QQG, GGG, GH, G4, CTQ, CTG, CTGH] + ([] if dis else [EIK])
    out = []
    for n in range(k + 1):
        for ks in itertools.combinations_with_replacement(kinds, n):
            p = sum(POWER[x] for x in ks)
            if p == k:
                out.append(([CUR, CUR] if dis else [OP, OP], list(ks)))
            if dis and p == k - 2:
                out += [([CTC, CUR], list(ks)), ([CUR, CTC], list(ks))]
    return out


def growth(n, start=0):
    """Restricted growth strings: flavour assignments up to renaming."""
    def rec(i, m):
        if i == n:
            yield []
            return
        for f in range(m + 1):
            for r in rec(i + 1, max(m, f + 1)):
                yield [f] + r
    return rec(0, start)


def enumerate_graphs(k, dis, op=None):
    found = {}
    for ext, ks in multisets(k, dis):
        kinds = [T] + ext + ks
        slots = [i for i, x in enumerate(kinds) if x in HASF]
        start = 1 if (not dis and op[0] in 'qQ') else 0  # PDF operator flavour is 0
        for sd in itertools.product([True, False], repeat=len(ks)):
            sides = [True, True, False] + list(sd)
            for fl in growth(len(slots), start):
                fm = dict(zip(slots, fl))
                hs = []
                for v, x in enumerate(kinds):
                    if v:
                        o = None if x != OP else (dual(op) if sides[v] else op)  # op_orient
                        hs += [(v, f) for f in signature(x, fm.get(v), o)]
                for m in matchings(hs):
                    g = G(kinds, sides, m)
                    if (is_dis(g) if dis else connected(g) and wilson_ok(g)) and not (
                            FULL_BLOB and leg_correction(g)):
                        key = canon(g, flav=dis) if dis or op == 'g' else canon_fixed0(g)
                        found.setdefault(key, g)
    return found


def canon_fixed0(g):
    fl = [f for f in flavours(g.edges) if f != 0]
    fps = [{0: 0, **dict(zip(fl, [1 + i for i in p]))} for p in itertools.permutations(range(len(fl)))]
    return min((base, rename(g.edges, vp, fp)) for vp, base in vperms(g) for fp in fps)


# ---------------------------------------------------------------- regions [RG.5], [RG.5a]
def no_target_se(g, A):
    H = [v for v in range(g.n) if v not in A]
    for i, e in enumerate(g.edges):
        for (v, _), (w, _) in (e, e[::-1]):
            if v in A or w in A or g.cut(e):
                continue
            for r in range(1, len(H) + 1):
                for W in itertools.combinations(H, r):
                    if v not in W or w in W:
                        continue
                    if any(j != i and ((a in W) != (b in W)) and a not in A and b not in A
                           for j, ((a, _), (b, _)) in enumerate(g.edges)):
                        continue  # W not closed under the other hard lines
                    if any(g.kinds[u] in PHOTON for u in W):
                        continue
                    if any(g.cut(x) and ((x[0][0] in W and x[1][0] in A) or (x[1][0] in W and x[0][0] in A))
                           for x in g.edges):
                        continue
                    return False
    return True


def region_fail(g, A):
    """None if A is a region, else the first failing clause of [RG.5]."""
    H = [v for v in range(g.n) if v not in A]
    if any(g.kinds[v] in PHOTON for v in A):
        return 'current_not_mem'
    if len(g.reach(0, lambda e: True, lambda v: v in A)) < len(A):
        return 'A_connected'
    if len(g.reach(H[0], lambda e: True, lambda v: v not in A)) < len(H):
        return 'H_connected'
    att = attachments(g, A)
    for s in (True, False):
        a = [x for x in att if x[1] == s]
        if not a:
            return 'attach_nonempty'
        if any(f[0] not in 'qQg' for f, _, _ in a):
            return 'attach_parton'
        if sum(isq(f) for f, _, _ in a) > 1:
            return 'attach_one_quark'
        if any(isq(f) and c for f, _, c in a):
            return 'attach_not_cut'
        tl = [f for ((v, f), (w, _)) in g.edges if v == 0 and g.sides[w] == s]
        if sum(isq(f) for f in tl) > 1:
            return 'target_one_quark'
        if any(f[0] in 'cC' for f in tl):
            return 'target_no_ghost'
    if not no_target_se(g, A):
        return 'no_target_selfEnergy'
    return None if not RG5B or h_photon(g, A) else 'H_photon'


RG5B = True      # clause [RG.5b] of [RG.5] (B107 (A), project lead 2026-12-23); False = the region condition before it


def h_photon(g, A):
    """[RG.5b]: every piece of the hard part joined by uncut lines contains a photon vertex."""
    H = {v for v in range(g.n) if v not in A}
    return all(any(g.kinds[u] in PHOTON for u in g.reach(v, lambda e: not g.cut(e), lambda u: u in H)) for v in H)


def attachments(g, A):
    """(field at the A end, side of the H end, cut?) for the A-H lines."""
    out = []
    for e in g.edges:
        for (v, f), (w, _) in (e, e[::-1]):
            if v in A and w not in A:
                out.append((f, g.sides[w], g.cut(e)))
    return out


def subsets(g):
    inner = [v for v in range(1, g.n) if g.kinds[v] not in PHOTON]
    for r in range(len(inner) + 1):
        for c in itertools.combinations(inner, r):
            yield frozenset((0,) + c)


def regions(g):
    return [A for A in subsets(g) if region_fail(g, A) is None]


# ---------------------------------------------------------------- evaluator scope
def walk(g, v, f):
    """walkQuark from the outgoing quark half-edge (v, f): visited vertices, returned to target?"""
    path, seen = [], set()
    while True:
        nxt = None
        for e in g.edges:
            for x, y in (e, e[::-1]):
                if x == (v, f):
                    nxt = y[0]
        if nxt is None or nxt in seen:
            return path, False
        if nxt == 0:
            return path, True
        if g.kinds[nxt] == OP:
            return path + [nxt], False
        seen.add(nxt)
        path.append(nxt)
        v = nxt


def tlegs(g):
    return [(f, g.sides[w], w) for ((v, f), (w, _)) in g.edges if v == 0]


def dis_chain(g):
    """Which of [GE.E24] / [GE.E24n] / [GE.E24g1] accepts the unprojected term."""
    legs = tlegs(g)
    qs = [(f, w) for f, _, w in legs if f[0] == 'q']
    nq = sum(isq(f) for f, _, _ in legs)
    if any(f[0] not in 'qQg' for f, _, _ in legs) or not qs or nq != 2 * len(qs):
        return None
    if len({f for f, _ in qs}) < len(qs):  # identical quark legs: walk each start separately
        starts = [w for _, w in qs]
    else:
        starts = None
    chains = []
    for f, w in qs:
        path, ok = [w], True
        sub, back = walk(g, w, f) if g.kinds[w] in (QQG, CUR, CTQ, CTC) else ([], False)
        chains.append(([w] + sub, back))
    ok = lambda v: g.kinds[v] in (QQG, CUR, CTQ, CTC)
    if not all(b for _, b in chains):
        return None
    on = set(v for c, _ in chains for v in c)
    rest = [v for v in range(1, g.n) if not (v in on and ok(v))]
    if len(qs) == 1:
        if not rest:
            return 'E24'
        fed = lambda v: g.kinds[v] == GGG and sorted(
            0 if w == 0 else 1 for e in g.edges for (a, _), (w, _) in (e, e[::-1]) if a == v and w != v
        ) == [0, 0, 1] and all(w == 0 or w in on for e in g.edges
                               for (a, _), (w, _) in (e, e[::-1]) if a == v)
        return 'E24g1' if all(fed(v) for v in rest) else None
    if rest:
        return None
    for e in g.edges:  # inner gluons on one chain
        if e[0][1] == 'g' and 0 not in (e[0][0], e[1][0]):
            if not any(e[0][0] in c and e[1][0] in c for c, _ in chains):
                return None
    return 'E24n'


def pdf_chain(g, op):
    if op == 'g':
        return None
    legs = tlegs(g)
    # [GE.E32] pdfGluonLegTarget (B94 item 1 (A)): one quark, one antiquark, all gluons at the Wilson line
    wilson = (len(legs) >= 3 and sum(f[0] == 'q' for f, _, _ in legs) == 1 and sum(f[0] == 'Q' for f, _, _ in legs) == 1
              and all(f[0] in 'qQ' or (f == 'g' and g.kinds[w] == EIK) for f, _, w in legs))
    if not (len(legs) == 2 or wilson):
        return None
    q = [(f, w) for f, _, w in legs if f[0] == 'q']
    if not q:
        return None
    f, w = q[0]
    p1 = [w] if g.kinds[w] == OP else [w] + (walk(g, w, f)[0] if g.kinds[w] == QQG else [])
    if g.kinds[p1[-1]] != OP:
        return None
    v2 = [v for v in range(g.n) if g.kinds[v] == OP and v != p1[-1]][0]
    out = [x[1] for e in g.edges for x in e if x[0] == v2 and x[1][0] == 'q']
    if not out:
        return None
    p2, back = walk(g, v2, out[0])
    if not back:
        return None
    on = set(p1 + p2)
    if all(v == 0 or g.kinds[v] in (OP, EIK) or (v in on and g.kinds[v] == QQG) for v in range(g.n)):
        return 'E32'
    return None


def cycles_off_target(g):
    """Independent loop directions that no target leg depends on (0: tree, 1: one, >=2: other)."""
    e = [x for x in g.edges if x[0][0] != 0 and x[1][0] != 0]
    comp, left = 0, set(range(1, g.n))
    while left:
        left -= g.reach(next(iter(left)), lambda x: True, lambda v: v != 0)
        comp += 1
    return len(e) - (g.n - 1) + comp


# ------------------------------- literal routing [GE.7] of one labelled representative
def labelled(g, rng):
    vp = list(range(g.n))
    rng.shuffle(vp)
    hs = [x for e in g.edges for x in e]
    n = len(hs)
    hp = list(range(n))
    rng.shuffle(hp)
    vtx, fld, pair = [0] * n, [''] * n, [0] * n
    for i, (v, f) in enumerate(hs):
        vtx[hp[i]], fld[hp[i]], pair[hp[i]] = vp[v], f, hp[i ^ 1]
    kinds, sides = [None] * g.n, [None] * g.n
    for v in range(g.n):
        kinds[vp[v]], sides[vp[v]] = g.kinds[v], g.sides[v]
    return vp, vtx, fld, pair, kinds, sides


def route(L, S=frozenset(), quark_first=False, root_off=False, photon_first=False):
    vp, vtx, fld, pair, kinds, sides = L
    nH, nV = len(vtx), len(kinds)
    tgt = lambda h: kinds[vtx[h]] == T or kinds[vtx[pair[h]]] == T
    iscut = lambda h: not tgt(h) and sides[vtx[h]] != sides[vtx[pair[h]]]
    cw = lambda h: iscut(h) and fld[h] == 'e'
    ph = [v for v in range(nV) if kinds[v] in PHOTON]
    if root_off:  # [GE.7a'] since 2026-12-23 (B127): photon vertices with a line off the target first
        ph = [v for v in ph if any(vtx[h] == v and not tgt(h) for h in range(nH))] or ph
    root = ph[0] if ph else 0

    def bfs(allowed, vis):
        vis = dict(vis)
        for _ in range(nV):
            for h in range(nH):
                if allowed(h) and vtx[h] not in vis and vtx[pair[h]] in vis:
                    vis[vtx[h]] = h
        return vis
    vis = {root: None}
    if any(cw(h) for h in range(nH)):
        vis = bfs(lambda h: not cw(h), bfs(lambda h: not tgt(h) and not cw(h), vis))
    else:
        if photon_first:  # g1, [GE.7b7]
            vis = bfs(lambda h: not tgt(h) and isq(fld[h]) and
                      (kinds[vtx[h]] in PHOTON or kinds[vtx[pair[h]]] in PHOTON), vis)
        if quark_first or photon_first:  # proposed change of [GE.7b6] (B94): spanning tree prefers quark lines
            vis = bfs(lambda h: not tgt(h) and isq(fld[h]), vis)
        vis = bfs(lambda h: not tgt(h), vis)
    vis = bfs(lambda h: True, vis)
    tree = {h for h in vis.values() if h is not None}
    chords = [h for h in range(nH) if h < pair[h] and h not in tree and pair[h] not in tree]

    def anc(u):
        out = [u]
        while vis[u] is not None:
            u = vtx[pair[vis[u]]]
            out.append(u)
        return out
    cc = lambda h, j: 1 if chords[j] == h else -1 if chords[j] == pair[h] else 0
    n = len(chords)
    sub = {v: [-sum(cc(h, j) for h in range(nH) if v in anc(vtx[h])) for j in range(n)] for v in range(nV)}
    lc = []
    for h in range(nH):
        if vis[vtx[h]] == h:
            lc.append(sub[vtx[h]])
        elif vis[vtx[pair[h]]] == pair[h]:
            lc.append([-x for x in sub[vtx[pair[h]]]])
        else:
            lc.append([cc(h, j) for j in range(n)])
    qv = bfs(lambda h: vtx[h] not in S and vtx[pair[h]] not in S, {root: None})
    qs = lambda v: 0 if kinds[v] not in PHOTON else (-1 if sides[v] else 1)

    def qanc(u):
        out = [u]
        while qv.get(u) is not None:
            u = vtx[pair[qv[u]]]
            out.append(u)
        return out
    subq = lambda v: sum(qs(u) for u in range(nV) if v in qanc(u))
    qc = [subq(vtx[h]) if qv.get(vtx[h], -1) == h else
          -subq(vtx[pair[h]]) if qv.get(vtx[pair[h]], -1) == pair[h] else 0 for h in range(nH)]
    return chords, lc, qc, iscut, tgt


def hard_cut_scope(g, A, S, trials=60, seed=1, quark_first=False, photon_first=False, labels=None):
    """[RG.11.d12] targetLoop and [GE.E14n] hardCut on random labellings: does hardPlus put a cut line
    with BOTH ends in the hard part on shell?  Returns the set of outcomes ('hard'/'collinear'/'none')."""
    rng, res = random.Random(seed), Counter()
    if labels is None:
        labels = (labelled(g, rng) for _ in range(trials))
    for L in labels:
        vp, vtx, fld, pair, kinds, sides = L
        Al = {vp[v] for v in A}
        chords, lc, qc, iscut, tgt = route(L, {vp[v] for v in S}, quark_first, root_off=True,
                                         photon_first=photon_first)
        n = len(chords)
        cuts = [h for h in range(len(vtx)) if iscut(h) and sides[vtx[h]] and fld[h] != 'e']
        coord = {}
        for h in cuts:
            for j in range(n):
                if lc[h][j] and chords[j] in (h, pair[h]):
                    coord.setdefault(h, j)
        if len(cuts) == 1:
            h = cuts[0]
            k = coord.get(h, next((j for j in range(n) if lc[h][j]), None))
        else:
            k = next((j for j in range(n) if any(kinds[vtx[h]] == T and lc[h][j] for h in range(len(vtx)))), None)
        dep = [h for h in cuts if k is not None and lc[h][k]]
        if len(dep) != 1:
            res['none'] += 1
        else:
            h = dep[0]
            res['hard' if vtx[h] not in Al and vtx[pair[h]] not in Al else 'collinear'] += 1
    return dict(res)


def insertion(g, external=False):
    """[GE.E27b] onShellInsertion / [G.37.E21] externalInsertion, on one labelled representative."""
    L = labelled(g, random.Random(3))
    vp, vtx, fld, pair, kinds, sides = L
    S = {vp[v] for A in regions(g) for v in A} if any(k in PHOTON for k in g.kinds) else set()
    chords, lc, qc, iscut, tgt = route(L, S)
    vec = lambda h: tuple(lc[h]) + (qc[h],)
    neg = lambda t: tuple(-x for x in t)
    R = range(len(vtx))
    if external:
        ref = {vec(h) for h in R if tgt(h)}
        return any(not iscut(h) and not tgt(h) and fld[h] != 'e' and (vec(h) in ref or neg(vec(h)) in ref)
                   for h in R)
    ref = {vec(h) for h in R if iscut(h) and fld[h] != 'e'}
    return any(not iscut(h) and not tgt(h) and fld[h] != 'e' and (vec(h) in ref or neg(vec(h)) in ref)
               for h in R)


def colour_zero(g):
    """Colour zeros independent of the target: tr T^a = 0 and f^{abb} = 0."""
    for v in range(1, g.n):
        if g.kinds[v] in (GGG, GH) and any(e[0][0] == v == e[1][0] for e in g.edges):
            return 'f^abb=0'
        if g.kinds[v] == QQG:
            path, _ = walk(g, v, [f for e in g.edges for x, f in e if x == v and f[0] == 'q'][0])
            if path and path[-1] == v or any(e[0][0] == v == e[1][0] for e in g.edges):
                others = [u for u in path if u != v]
                if all(g.kinds[u] not in (QQG,) for u in others):
                    return 'tr T^a=0'
    return None


def support_zero(g):
    """A set of vertices on one side of the cut, joined by uncut lines, without a target leg: it has only
    cut lines (positive plus momentum) and possibly q (q^2 < 0, q^+ < 0) or an operator (the cut Wilson
    line carries xi P^+ > 0).  Momentum conservation has no solution, so the graph is 0 (paper argument)."""
    for v in range(1, g.n):
        comp = g.reach(v, lambda e: not g.cut(e) and 0 not in (e[0][0], e[1][0]))
        if not any(0 in (e[0][0], e[1][0]) and (e[0][0] in comp or e[1][0] in comp) for e in g.edges):
            return 'support0'
    return None


def wall_zero(g):
    return support_zero(g) or colour_zero(g)


# ---------------------------------------------------------------- collinear content and pairing
def content(g, A):
    """Canonical form of the collinear side: A with its internal lines and its A-H lines, where the
    H end is replaced by (field, side, cut).  For a PDF graph A = complement of operators and
    eikonal vertices, so equal contents = same collinear factor up to the Wilson-line ordering."""
    A = sorted(A)
    inn = [e for e in g.edges if e[0][0] in A and e[1][0] in A]
    att = [(v, f, g.sides[w]) for e in g.edges for (v, f), (w, _) in (e, e[::-1]) if v in A and w not in A]
    fl = sorted({int(f[1:]) for e in inn for _, f in e if isq(f)} | {int(f[1:]) for _, f, _ in att if isq(f)})
    rest = [v for v in A if v]
    best = None
    for p in itertools.permutations(range(1, len(rest) + 1)):
        vp = {0: 0, **dict(zip(rest, p))}
        lab = tuple(sorted((vp[v], g.kinds[v], g.sides[v]) for v in rest))
        for q in itertools.permutations(range(len(fl))):
            fp = dict(zip(fl, q))
            fn = lambda f: f[0] + str(fp[int(f[1:])]) if isq(f) else f
            c = (lab, rename(inn, vp, fp), tuple(sorted((vp[v], fn(f), s) for v, f, s in att)))
            best = c if best is None or c < best else best
    return best


def show(g):
    nm = {}
    cnt = Counter()
    for v, k in enumerate(g.kinds):
        cnt[k] += 1
        nm[v] = 'T' if v == 0 else '%s%d%s' % (k, cnt[k], 'L' if g.sides[v] else 'R')
    return ' '.join(sorted('%s-%s-%s%s' % (nm[v], f, nm[w], '|' if g.cut(((v, f), (w, h))) else '')
                           for (v, f), (w, h) in g.edges)), nm


def orbits(graphs, pdf=False):
    """Classes modulo Hermitian and charge conjugation."""
    seen, out = set(), []
    for key, g in graphs.items():
        if key in seen:
            continue
        orb = set()
        for s, c in ((0, 0), (1, 1), (0, 1), (1, 0)):
            if pdf and c != s:
                continue
            orb.add((canon_fixed0 if pdf else canon)(transform(g, s, c)))
        seen |= orb
        out.append((g, len(orb)))
    return out


def legname(g):
    c = lambda s: ''.join(sorted(f[0] for f, x, _ in tlegs(g) if x == s)) or '-'
    return c(True) + '/' + c(False)


def summary(k, verbose):
    dis = enumerate_graphs(k, True)
    pdf = {op: enumerate_graphs(k, False, op) for op in ('q0', 'Q0', 'g')}
    print('=== k = %d: DIS %d (%d mod conjugations); PDF q %d, qbar %d, g %d' % (
        k, len(dis), len(orbits(dis)), len(pdf['q0']), len(pdf['Q0']), len(pdf['g'])))
    withreg = {key: regions(g) for key, g in dis.items()}
    print('DIS with a region: %d; region terms: %d' % (sum(bool(r) for r in withreg.values()),
                                                       sum(map(len, withreg.values()))))
    why = Counter()
    for key, g in dis.items():
        if not withreg[key]:
            why[tuple(sorted({region_fail(g, A) for A in subsets(g)}))] += 1
    print('no-region reasons:', dict(why.most_common(8)))
    pdfkeys = defaultdict(list)
    for op in ('q0', 'Q0', 'g'):
        for g in pdf[op].values():
            A = frozenset(v for v in range(g.n) if g.kinds[v] not in (OP, EIK))
            pdfkeys[content(g, A)].append((op, g))
    dkeys = defaultdict(list)
    for key, g in dis.items():
        for A in withreg[key]:
            hp = sum(POWER[g.kinds[v]] for v in range(g.n) if v not in A)
            att = attachments(g, A)
            nk = sum(f == 'g' for f, _, _ in att) - (0 if any(isq(f) for f, _, _ in att) else 2)
            dkeys[content(g, A)].append((g, A, hp, nk))
    if verbose:
        print('--- DIS classes with a region, modulo conjugations')
        for g, m in orbits({q: x for q, x in dis.items() if withreg[q]}):
            s, nm = show(g)
            S = frozenset(v for A in regions(g) for v in A)
            print('[x%d aut%d] %s  legs %s  chain %s  loops %d%s%s' % (
                m, aut(g), s, legname(g), dis_chain(g), cycles_off_target(g),
                '  onShellIns' if insertion(g) else '', '  ' + wall_zero(g) if wall_zero(g) else ''))
            for A in regions(g):
                hp = sum(POWER[g.kinds[v]] for v in range(g.n) if v not in A)
                att = attachments(g, A)
                q = any(isq(f) for f, _, _ in att)
                nk = sum(f == 'g' for f, _, _ in att) - (0 if q else 2)
                tk = sum(1 for f, _, w in tlegs(g) if f == 'g' and w not in A)
                ps = [op for op, _ in pdfkeys.get(content(g, A), [])]
                pc = sum(pdf_chain(h, op) is not None for op, h in pdfkeys.get(content(g, A), []))
                cov = 'chain' if q and dis_chain(g) == 'E24' else '0(scope)'
                print('    A={%s} hardpow %d K %d tgtK %d %s | %s hardcut %s (quark-first %s, photon-first %s) | PDF graphs %d (in scope %d)' % (
                    ','.join(nm[v] for v in sorted(A)), hp, nk, tk, 'C1xf0' if hp - nk == 2 else 'C0xf',
                    cov, hard_cut_scope(g, A, S), hard_cut_scope(g, A, S, quark_first=True),
                    hard_cut_scope(g, A, S, photon_first=True), len(ps), pc))
    miss = Counter()
    for c, d in dkeys.items():
        d0 = [x for x in d if x[2] == x[3]]
        if d0 and not pdfkeys.get(c):
            miss[show(d0[0][0])[0]] += 1
    print('--- DIS region classes with tree-level hard part and NO PDF graph of equal content: %d' % len(miss), *miss)
    print('--- PDF classes: scope')
    for op in ('q0', 'g'):
        tab = Counter()
        for g in pdf[op].values():
            A = frozenset(v for v in range(g.n) if g.kinds[v] not in (OP, EIK))
            paired = any(x[2] == x[3] for x in dkeys.get(content(g, A), []))
            ks = '+'.join(sorted(x for x in g.kinds if x not in (T, OP))) or 'tree'
            tab[(ks, legname(g), pdf_chain(g, op) or '0(scope)', 'paired' if paired else 'UNPAIRED',
                 wall_zero(g) or '', cycles_off_target(g))] += 1
        for t, n in sorted(tab.items()):
            print('  op %s  %3d  %-14s legs %-9s %-9s %-9s %-9s loops %d' % ((op[0], n) + t))
    return dis, pdf


# ---------------------------------------------------------------- numerical factor checks
def ward_check():
    """Two K-gluons on the struck quark (same side), collinear projected, against the Wilson product.
    row = ubar(p) k1/ S(p-k1) k2/ S(p-k1-k2),  expected  ubar(p) k1+... = ubar(p) / ((p.k1)(p.(k1+k2))) * p.k1 p.k2,
    ordering by ordering (no commutator).  Also one lone vertex between two cut lines: ubar(p) k/ v(p') = 0."""
    I = 1j
    s = [[[0, 1], [1, 0]], [[0, -I], [I, 0]], [[1, 0], [0, -1]]]
    Z = [[0] * 4 for _ in range(4)]

    def gam(m):
        M = [r[:] for r in Z]
        for a in range(2):
            for b in range(2):
                if m == 0:
                    M[a][b + 2] = M[a + 2][b] = 1 if a == b else 0
                else:
                    M[a][b + 2], M[a + 2][b] = s[m - 1][a][b], -s[m - 1][a][b]
        return M
    gs, met = [gam(m) for m in range(4)], [1, -1, -1, -1]
    sl = lambda p: [[sum(met[m] * p[m] * gs[m][a][b] for m in range(4)) for b in range(4)] for a in range(4)]
    mul = lambda A, B: [[sum(A[a][c] * B[c][b] for c in range(4)) for b in range(4)] for a in range(4)]
    dot = lambda p, q: sum(met[m] * p[m] * q[m] for m in range(4))
    sub = lambda p, q: [a - b for a, b in zip(p, q)]
    p = [3.0, 1.2, -0.7, 0]
    p[3] = -(9 - 1.2 ** 2 - 0.7 ** 2) ** 0.5  # on shell, generic direction
    k1, k2 = [0.31, 0, 0, 0.31], [0.57, 0, 0, 0.57]  # plus-collinear, massless
    S = lambda r: [[x / dot(r, r) for x in row] for row in sl(r)]
    lhs = mul(mul(mul(mul(sl(p), sl(k1)), S(sub(p, k1))), sl(k2)), S(sub(sub(p, k1), k2)))
    rhs = dot(p, k2) / dot(p, [a + b for a, b in zip(k1, k2)])
    e1 = max(abs(lhs[a][b] - rhs * sl(p)[a][b]) for a in range(4) for b in range(4))
    r = [1.1, 0.4, 0.2, (1.21 - 0.16 - 0.04) ** 0.5]
    k = [a + b for a, b in zip(p, r)]
    m = mul(mul(sl(p), sl(k)), sl(r))
    e2 = max(abs(x) for row in m for x in row)
    print('ward check: two K-gluons ordering by ordering %.1e; lone vertex between cut lines %.1e' % (e1, e2))


def contents(k):
    """Region classes with tree-level H, by collinear content: DIS and PDF multiplicities and scope."""
    dis = enumerate_graphs(k, True)
    pk = defaultdict(list)
    for op in ('q0', 'Q0', 'g'):
        for g in enumerate_graphs(k, False, op).values():
            pk[content(g, frozenset(v for v in range(g.n) if g.kinds[v] not in (OP, EIK)))].append((op, g))
    dk = defaultdict(list)
    for g in dis.values():
        for A in regions(g):
            q = any(isq(f) for f, _, _ in attachments(g, A))
            nk = sum(f == 'g' for f, _, _ in attachments(g, A)) - (0 if q else 2)
            if sum(POWER[g.kinds[v]] for v in range(g.n) if v not in A) == nk:
                dk[content(g, A)].append((g, q, A))
    print('=== k = %d: tree-H region classes by collinear content: %d contents, %d region terms' % (
        k, len(dk), sum(map(len, dk.values()))))
    tab = Counter()
    for c, d in dk.items():
        live = [x for x in d if not wall_zero(x[0])]
        plive = [(op, g) for op, g in pk[c] if not wall_zero(g)]
        lab, inn, att = c
        ks = '+'.join(x[1] + ('L' if x[2] else 'R') for x in lab) or '-'
        at = ' '.join(f[0] + ('L' if s else 'R') + ('' if v else '*') for v, f, s in att)
        tab[(at, ks, 'n%d' % len(inn), len(d), len(live), sum(q and dis_chain(g) == 'E24' for g, q, _ in live),
             len(pk[c]), len(plive), sum(pdf_chain(g, op) is not None for op, g in plive))] += 1
    print('  A-H lines (* = from T) | A vertices | A-internal lines | DIS, nonzero, in scope | PDF, nonzero, in scope | x contents')
    for t, n in sorted(tab.items(), key=str):
        print('  %-14s| %-14s| %s | %d %d %d | %d %d %d | x%d' % (t + (n,)))


def rg5b_check():
    """What the clause [RG.5b] removes, whether the PDF partners survive, and whether {T} is still the top region."""
    global RG5B
    for k in (0, 1, 2):
        for scope in ('kept',):
            dis = [g for g in enumerate_graphs(k, True).values() if scope == 'all' or not leg_correction(g)]
            pk = defaultdict(int)
            for op in ('q0', 'Q0', 'g'):
                for g in enumerate_graphs(k, False, op).values():
                    if scope == 'all' or not leg_correction(g):
                        pk[content(g, frozenset(v for v in range(g.n) if g.kinds[v] not in (OP, EIK)))] += 1
            RG5B = False
            old = [regions(g) for g in dis]
            RG5B = True
            new = [regions(g) for g in dis]
            tab, lost, bad = Counter(), defaultdict(list), []
            for g, o, n in zip(dis, old, new):
                assert set(n) <= set(o)
                for A in o:
                    att = attachments(g, A)
                    nk = sum(f == 'g' for f, _, _ in att) - (0 if any(isq(f) for f, _, _ in att) else 2)
                    if sum(POWER[g.kinds[v]] for v in range(g.n) if v not in A) == nk:
                        lost[content(g, A)].append(A in n)
                    if A not in n:
                        tab['nonzero' if dis_chain(g) and not wall_zero(g) else 'zero: ' + (wall_zero(g) or 'scope')] += 1
                if n and frozenset((0,)) not in n and no_target_se(g, frozenset((0,))):
                    bad.append((show(g)[0], [sorted(A) for A in n]))
            print('k = %d, %s graphs %d: region terms %d -> %d, removed %s; graphs with a region %d -> %d' % (
                k, scope, len(dis), sum(map(len, old)), sum(map(len, new)), dict(tab), sum(map(bool, old)), sum(map(bool, new))))
            print('   tree-H contents: %d; without PDF graph before / after: %d / %d; contents that lose every DIS term: %d, of these with a PDF graph: %d' % (
                len(lost), sum(c not in pk for c in lost), sum(any(l) and c not in pk for c, l in lost.items()),
                sum(not any(l) for l in lost.values()), sum(not any(l) and c in pk for c, l in lost.items())))
            print('   [RG.T8]: graphs with a region, {T} passes [RG.5a], {T} not a region: %d' % len(bad))
            for b in bad:
                print('      ', *b)


def full_blob_compare():
    """Counts with and without the full-blob rule, and the variants of its wording."""
    for k in (0, 1, 2):
        for name in ('dis', 'q0', 'g'):
            gs = list((enumerate_graphs(k, True) if name == 'dis' else enumerate_graphs(k, False, name)).values())
            out = [g for g in gs if leg_correction(g)]
            keep = [g for g in gs if not leg_correction(g)]
            uncut = sum(not leg_correction(g, cut_ok=False) for g in out)
            tad = [g for g in keep if leg_correction(g, need_leg=False)]
            print('k=%d %-3s all %d  removed %d  kept %d | removed only through a cut leaving line %d (nonzero by '
                  'support/colour %d) | kept tadpoles %d (nonzero %d)' % (
                      k, name, len(gs), len(out), len(keep), uncut,
                      sum(not leg_correction(g, cut_ok=False) and not wall_zero(g) for g in out),
                      len(tad), sum(not wall_zero(g) for g in tad)))
            if name != 'dis':
                sc = Counter((bool(leg_correction(g)), pdf_chain(g, name) is not None) for g in gs)
                print('      PDF kept: in scope %d, out %d; removed: in scope %d, out %d' % (
                    sc[False, True], sc[False, False], sc[True, True], sc[True, False]))
                left = Counter(('+'.join(sorted(x for x in g.kinds if x not in (T, OP))) or 'tree', legname(g))
                               for g in keep if pdf_chain(g, name) is None and not wall_zero(g))
                print('      kept, out of scope, nonzero:', dict(left))
                continue
            for lab, h in (('all', gs), ('kept', keep)):
                rt = [(g, A) for g in h for A in regions(g)]
                typ = Counter()
                for g, A in rt:
                    hp = sum(POWER[g.kinds[v]] for v in range(g.n) if v not in A)
                    att = attachments(g, A)
                    nk = sum(f == 'g' for f, _, _ in att) - (0 if any(isq(f) for f, _, _ in att) else 2)
                    typ['C1f0' if hp - nk == 2 else 'C0f'] += 1
                only_c = sum(region_fail(g, A) == 'no_target_selfEnergy' for g in h for A in subsets(g))
                print('      %-4s with region %d, region terms %d %s; subsets failing only clause (c): %d' % (
                    lab, len({id(g) for g, _ in rt}), len(rt), dict(typ), only_c))


if __name__ == '__main__':
    FULL_BLOB = '--full-blob' in sys.argv
    if '--full-blob-compare' in sys.argv:
        full_blob_compare()
        sys.exit()
    if '--rg5b' in sys.argv:
        FULL_BLOB = True
        rg5b_check()
        sys.exit()
    if '--ward' in sys.argv:
        ward_check()
        sys.exit()
    if '--contents' in sys.argv:
        for k in (0, 1, 2):
            contents(k)
        sys.exit()
    args = [int(a) for a in sys.argv[1:] if a.isdigit()] or [0, 1, 2]
    for k in args:
        summary(k, 2 if '-vv' in sys.argv else 1)
