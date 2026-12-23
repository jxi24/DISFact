#!/usr/bin/env python3
"""B94 item 4 (A): effect of the quark-line pass in [GE.7b6] `bfsSeed`. Standard library only.

Transliterates [GE.7a]-[GE.7n] (tree, chords, loop coefficients; not the `q` flow [GE.7c'], [GE.7m], which
does not use this tree), [GE.E14f]/[GE.E14g] (cut lines, solve loops), [RG.11.d12] `targetLoop`, [GE.E14n] `hardCut`.
The substitutions [RG.11.d5] keep every plus component, so `plusCoeff` = `loopCoeff` in `hardCut`.
It does not run Lean. Skeletons are hand-written, labellings (vertices and half-edges) are random,
and every admissible cut of each labelled forward graph is taken.
Usage: b94_item4_routing.py [labellings per graph, default 200]
"""
import itertools, random, sys
from collections import Counter

class G:
    """kinds: list of vertex kinds; lines: (u, v, field), field 'q' leaves u as quark, v as antiquark."""
    def __init__(s, kinds, lines):
        s.kind = list(kinds); s.vtx = []; s.pair = []; s.f = []; s.line = []
        for n, (u, v, f) in enumerate(lines):
            i = len(s.vtx); s.vtx += [u, v]; s.pair += [i+1, i]; s.line += [n, n]
            s.f += ['q', 'qbar'] if f == 'q' else [f, f]
        s.nV, s.nH = len(s.kind), len(s.vtx); s.loops = s.nH//2 - s.nV + 1
    def relabel(s, rng):
        p = list(range(s.nV)); r = list(range(s.nH)); rng.shuffle(p); rng.shuffle(r)
        t = object.__new__(G); t.nV, t.nH, t.loops = s.nV, s.nH, s.loops
        t.kind = [None]*s.nV; t.vtx = [0]*s.nH; t.pair = [0]*s.nH; t.f = [0]*s.nH; t.line = [0]*s.nH
        for v in range(s.nV): t.kind[p[v]] = s.kind[v]
        for h in range(s.nH):
            t.vtx[r[h]] = p[s.vtx[h]]; t.pair[r[h]] = r[s.pair[h]]; t.f[r[h]] = s.f[h]; t.line[r[h]] = s.line[h]
        t.vname = {p[v]: v for v in range(s.nV)}
        return t

def bfs_from(g, ok, vis):
    vis = list(vis)
    for _ in range(g.nV):
        for h in range(g.nH):
            if ok(h) and vis[g.vtx[h]] is None and vis[g.vtx[g.pair[h]]] is not None: vis[g.vtx[h]] = h
    return vis

def is_cut(g, side, h):
    a, b = g.vtx[h], g.vtx[g.pair[h]]
    return g.kind[a] != 'T' and g.kind[b] != 'T' and side[a] != side[b]

def tree(g, side, mode):
    """mode: 'old'; 'new' (quark pass if no cut Wilson line); 'newpdf' (quark pass always)."""
    ph = [v for v in range(g.nV) if g.kind[v] == 'J']; root = ph[0] if ph else 0
    init = [-1 if v == root else None for v in range(g.nV)]
    at = lambda h: 'T' in (g.kind[g.vtx[h]], g.kind[g.vtx[g.pair[h]]])
    cw = lambda h: is_cut(g, side, h) and g.f[h] == 'eik'
    qk = lambda h: g.f[h] in ('q', 'qbar')
    has = any(cw(h) for h in range(g.nH))
    if mode == 'newpdf' or (mode == 'new' and not has): init = bfs_from(g, lambda h: qk(h) and not at(h), init)
    if has: init = bfs_from(g, lambda h: not cw(h), bfs_from(g, lambda h: not at(h) and not cw(h), init))
    else: init = bfs_from(g, lambda h: not at(h), init)
    return bfs_from(g, lambda h: True, init), root

def subtree(g, up, v):
    out = set()
    for u in range(g.nV):
        w = u
        while w != v and up[w] != -1: w = g.vtx[g.pair[up[w]]]
        if w == v: out.add(u)
    return out

def routing(g, side, mode):
    up, root = tree(g, side, mode); assert None not in up
    istree = lambda h: up[g.vtx[h]] == h or up[g.vtx[g.pair[h]]] == g.pair[h]
    ch = [h for h in range(g.nH) if h < g.pair[h] and not istree(h)]; assert len(ch) == g.loops
    cc = lambda h, j: 1 if ch[j] == h else -1 if ch[j] == g.pair[h] else 0
    sub = {v: subtree(g, up, v) for v in range(g.nV)}
    def coeff(h, j):
        for s, e in ((1, h), (-1, g.pair[h])):
            if up[g.vtx[e]] == e: return s * -sum(cc(k, j) for k in range(g.nH) if g.vtx[k] in sub[g.vtx[e]])
        return cc(h, j)
    L = [[coeff(h, j) for j in range(g.loops)] for h in range(g.nH)]
    for h in range(g.nH): assert L[g.pair[h]] == [-x for x in L[h]]
    for v in range(g.nV):
        assert all(sum(L[h][j] for h in range(g.nH) if g.vtx[h] == v) == 0 for j in range(g.loops))
    for j, c in enumerate(ch): assert L[c] == [int(i == j) for i in range(g.loops)]
    return ch, L

def cuts(g, pdf):
    """Side assignments: target left with legs on both sides, one J/O per side, admissible cut lines."""
    t = g.kind.index('T')
    for s in itertools.product((True, False), repeat=g.nV):
        ops = [s[v] for v in range(g.nV) if g.kind[v] in ('J', 'O')]
        legs = {s[g.vtx[g.pair[h]]] for h in range(g.nH) if g.vtx[h] == t}
        if s[t] and sorted(ops) == [False, True] and legs == {True, False}:
            if pdf or not any(is_cut(g, s, h) and g.f[h] == 'eik' for h in range(g.nH)): yield s

def hard_cut(g, side, ch, L):
    reps = [h for h in range(g.nH) if is_cut(g, side, h) and side[g.vtx[h]] and g.f[h] != 'eik']
    if len(reps) == 1:   # solveLoops.head?
        h = reps[0]; c = [j for j in range(g.loops) if L[h][j] and ch[j] in (h, g.pair[h])]
        c = c or [j for j in range(g.loops) if L[h][j]]; k = c[0] if c else None
    else:                # first loop on a target half-edge
        c = [j for j in range(g.loops) if any(L[h][j] for h in range(g.nH) if g.kind[g.vtx[h]] == 'T')]
        k = c[0] if c else None
    hit = [h for h in reps if k is not None and L[h][k]]
    return reps, (hit[0] if len(hit) == 1 else None)

def connected(g, A):
    A = set(A); seen = {min(A)}; todo = [min(A)]
    while todo:
        v = todo.pop()
        for h in range(g.nH):
            w = g.vtx[g.pair[h]]
            if g.vtx[h] == v and w in A and w not in seen: seen.add(w); todo.append(w)
    return seen == A

def excluded(g, side):
    """A piece of one side (target removed) with no target leg: its cut lines carry total momentum +-q or 0,
    but q+ < 0 and every cut line has positive plus momentum, so the graph vanishes."""
    t = g.kind.index('T'); todo = set(range(g.nV)) - {t}
    while todo:
        X = {min(todo)}; grow = True
        while grow:
            new = {g.vtx[g.pair[h]] for h in range(g.nH) if g.vtx[h] in X} - {t} - X
            new = {v for v in new if side[v] == side[min(X)]}; X |= new; grow = bool(new)
        todo -= X
        if not any(g.vtx[h] in X and g.vtx[g.pair[h]] == t for h in range(g.nH)): return True
    return False

def regions(g, side):
    """[RG.5] without `no_target_selfEnergy` (so possibly a few more vertex sets than Lean has)."""
    t = g.kind.index('T'); other = [v for v in range(g.nV) if g.kind[v] not in ('T', 'J')]
    isq = lambda h: g.f[h] in ('q', 'qbar')
    for s in (True, False):
        if sum(isq(h) for h in range(g.nH) if g.vtx[h] == t and side[g.vtx[g.pair[h]]] == s) > 1: return
    for r in range(len(other)+1):
        for X in itertools.combinations(other, r):
            A = {t, *X}; H = set(range(g.nV)) - A
            if not connected(g, A) or not connected(g, H): continue
            att = [h for h in range(g.nH) if g.vtx[h] in A and g.vtx[g.pair[h]] in H]
            per = [[h for h in att if side[g.vtx[g.pair[h]]] == s] for s in (True, False)]
            if all(per) and all(sum(map(isq, p)) <= 1 for p in per) and not any(isq(h) and is_cut(g, side, h) for h in att):
                yield A

def signature(g, ch, L):
    """Routing in unlabelled form: each loop as a set of (line, sign), up to loop sign and order."""
    first = {}
    for h in range(g.nH):   # a label-independent orientation: along the quark, else from the smaller skeleton vertex
        fwd = g.f[h] == 'q' or (g.f[h] in ('g', 'eik') and g.vname[g.vtx[h]] < g.vname[g.vtx[g.pair[h]]])
        if fwd: first[g.line[h]] = h
    out = []
    for j in range(g.loops):
        c = tuple(L[first[n]][j] for n in sorted(first)); out.append(max(c, tuple(-x for x in c)))
    return tuple(sorted(out))

def chain(word, extra=(), more=()):
    """One quark line T -> word -> T; x, y are qqg vertices, J photons, c a ctQuark."""
    k = ['T'] + [{'J': 'J', 'c': 'c'}.get(a, 'q') for a in word]
    ls = [(i, (i+1) % len(k), 'q') for i in range(len(k))]
    at = {a: i+1 for i, a in enumerate(word) if a not in 'Jc'}
    return G(k + list(more), ls + [(at.get(a, a), at.get(b, b), 'g') for a, b in extra])

xy = [('x', 'y')]; TT = [('x', 0), ('y', 0)]
DIS = {'handbag': chain('JJ'), 'ctQuark cut line': chain('JcJ'),
  'ladder xJJy': chain('xJJy', xy), 'vertex xJyJ': chain('xJyJ', xy), 'vertex JxJy': chain('JxJy', xy),
  'self-energy JxyJ': chain('JxyJ', xy), 'one target gluon JxJ': chain('JxJ', [('x', 0)]),
  'one target gluon xJJ': chain('xJJ', [('x', 0)]), 'one target gluon JJx': chain('JJx', [('x', 0)])}
for w in ('xyJJ', 'xJyJ', 'xJJy', 'JxyJ', 'JxJy', 'JJxy'): DIS['two target gluons '+w] = chain(w, TT)
for w in ('xJJ', 'JxJ', 'JJx'): DIS['ggg on target '+w] = chain(w, [('x', 4), (4, 0), (4, 0)], ['ggg'])
def loop4(word):
    n = {a: i+1 for i, a in enumerate(word)}
    return G(['T'] + ['J' if a in 'JK' else 'q' for a in word],
             [(i+1, (i+1) % 4+1, 'q') for i in range(4)] + [(n['x'], 0, 'g'), (n['y'], 0, 'g')])
for w in ('xJKy', 'xKJy', 'xJyK'): DIS['gluon channel '+w] = loop4(w)
def two_lines(a, b, gl):
    k = ['T'] + ['J' if c == 'J' else 'q' for c in a+b]; n, m = len(a), len(b)
    p = [0]+list(range(1, n+1))+[0]; r = [0]+list(range(n+1, n+m+1))+[0]
    ls = [(p[i], p[i+1], 'q') for i in range(n+1)] + [(r[i], r[i+1], 'q') for i in range(m+1)]
    return G(k, ls + ([gl] if gl else []))
DIS["cat's ears, order 0"] = two_lines('J', 'J', None)
DIS["cat's ears xJ|yJ"] = two_lines('xJ', 'yJ', (1, 3, 'g')); DIS["cat's ears xJ|Jy"] = two_lines('xJ', 'Jy', (1, 4, 'g'))
DIS["cat's ears Jx|Jy"] = two_lines('Jx', 'Jy', (2, 4, 'g')); DIS['four-quark JxJ|y'] = two_lines('JxJ', 'y', (2, 4, 'g'))
# PDF: T -q- ... O1 ~ O2 ... -q- T; e = eikonalG
PDF = {'tree': G('TOO', [(0, 1, 'q'), (2, 0, 'q'), (1, 2, 'eik')]),
  'ladder': G('TqOOq', [(0, 1, 'q'), (1, 2, 'q'), (3, 4, 'q'), (4, 0, 'q'), (2, 3, 'eik'), (1, 4, 'g')]),
  'quark-Wilson left': G('TqOeO', [(0, 1, 'q'), (1, 2, 'q'), (4, 0, 'q'), (2, 3, 'eik'), (3, 4, 'eik'), (1, 3, 'g')]),
  'Wilson-Wilson': G('TOeeO', [(0, 1, 'q'), (4, 0, 'q'), (1, 2, 'eik'), (2, 3, 'eik'), (3, 4, 'eik'), (2, 3, 'g')]),
  'one target gluon': G('TOeO', [(0, 1, 'q'), (3, 0, 'q'), (1, 2, 'eik'), (2, 3, 'eik'), (2, 0, 'g')])}

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(94); bad = item4 = 0
    print('DIS graphs: cuts, region terms; hardCut = quark/gluon/none over region terms; distinct routings up to loop sign')
    for name, g0 in DIS.items():
        res = {m: Counter() for m in ('old', 'new')}; sig = {m: set() for m in res}; gch = Counter(); nc = nr = dep = 0
        for _ in range(n):
            g = g0.relabel(rng); cs = list(cuts(g, False)); nc = len(cs)
            for m in res:
                R = [routing(g, s, m) for s in cs]
                dep += any(r != R[0] for r in R)
                if not R: continue
                sig[m].add(signature(g, *R[0]))
                if m == 'new': gch[all(g.f[h] != 'g' or h in R[0][0] or g.pair[h] in R[0][0] for h in range(g.nH) )] += 1
                for s, (ch, L) in zip(cs, R):
                    k = sum(1 for _ in regions(g, s))
                    if m == 'new': nr += k
                    reps, h = hard_cut(g, s, ch, L)
                    if k and excluded(g, s): res[m]['zero by kinematics'] += k; continue
                    if m == 'new' and k and any(g.f[r] == 'g' for r in reps) and not name.startswith('ggg'):
                        item4 += k; bad += k*(h is None or g.f[h] == 'g')
                    if k: res[m][f'{len(reps)}cut:' + ('none' if h is None else {'g': 'gluon'}.get(g.f[h], 'quark'))] += k
        bad += dep
        print(f"{name:28s} cuts {nc:2d} regions/label {nr/n:4.1f} cut-dependent {dep} | old {dict(res['old'])} ({len(sig['old'])}) "
              f"| new {dict(res['new'])} ({len(sig['new'])}) all gluons chords: {dict(gch)}")
    print('PDF graphs: distinct routings old / new / newpdf; cut Wilson line always a chord; labellings changed by newpdf')
    for name, g0 in PDF.items():
        sig = {m: set() for m in ('old', 'new', 'newpdf')}; ok = Counter(); ch_ = 0; same = True
        for _ in range(n):
            g = g0.relabel(rng)
            for s in cuts(g, True):
                R = {m: routing(g, s, m) for m in sig}; same &= R['old'] == R['new']; ch_ += R['old'] != R['newpdf']
                for m, (ch, L) in R.items():
                    sig[m].add(signature(g, ch, L))
                    ok[m] += any(is_cut(g, s, c) and g.f[c] == 'eik' for c in ch) == False
        print(f"{name:20s} {[len(x) for x in sig.values()]} Wilson not chord: {dict(ok)} old=new: {same} changed by newpdf: {ch_}")
    print(f'item 4 region terms (cut gluon, no ggg): {item4}; failures (cut-dependent routing, or hardCut not the quark): {bad}')
    sys.exit(bool(bad))
main()
