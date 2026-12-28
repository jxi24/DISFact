"""B137 step 1a: nested approximator terms (larger A is applied first: R' < R iff A(R) < A(R')) and the pair projections they get."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
from p4_k2_classify import *
from collections import Counter
def att(g, A):
    out = []
    for i, e in enumerate(g.edges):
        for (v, f), (w, _) in (e, e[::-1]):
            if v in A and w not in A: out.append((i, f, g.sides[w], g.cut(e)))
    return out
def pairs(g, A):
    """candidate pair projections of [RG.11.d8] on a term without one: list of (type, {edge ids})"""
    a = att(g, A)
    q = {s: [x for x in a if isq(x[1]) and x[2] == s] for s in (True, False)}
    if len(q[True]) == 1 == len(q[False]): return 'q', [frozenset((q[True][0][0], q[False][0][0]))], [q[True][0][0], q[False][0][0]]
    if not q[True] and not q[False]:
        l = {s: [x[0] for x in a if x[1] == 'g' and x[2] == s and not x[3]] for s in (True, False)}
        return 'g', [frozenset((x, y)) for x in l[True] for y in l[False]], None
    return 'mixed', [], None
def step(g, A, ps):
    ty, new, _ = pairs(g, A)
    if ty == 'mixed': return [(ps, 'mixed')]
    if ty == 'g':
        return [((('g', e),), 'first') for e in new] if not ps else [(ps, 'gluon branch, unchanged')]
    if not ps: return [((('q', new[0]),), 'first')]
    used = frozenset().union(*(e for _, e in ps))
    return [((('q', new[0]),) + ps, 'SECOND')] if not (used & new[0]) else [(ps, 'shares edge')]
for k in map(int, sys.argv[1:] or ['0', '1', '2']):
    tot = Counter(); n = 0
    for key, g in enumerate_graphs(k, True).items():
        R = regions(g)
        def chains(top, ps0=()):
            yield ()
        seqs = [(A,) for A in R]
        i = 0
        while i < len(seqs):
            s = seqs[i]; i += 1
            seqs += [s + (B,) for B in R if B < s[-1]]
        hit = []
        for s in seqs:
            if len(s) < 2: continue
            ts = [((), '')]
            for A in s: ts = [u for ps, _ in ts for u in step(g, A, ps)]
            for ps, why in ts:
                tot[(len(s), why, '+'.join(t for t, _ in ps))] += 1
                if why == 'SECOND': hit.append((s, ps))
        if hit:
            n += 1
            d, nm = show(g)
            print('k=%d' % k, 'legs', legname(g), 'chain', dis_chain(g), '|', d)
            for s, ps in hit: print('     ', ' then '.join('{' + ','.join(sorted(nm[v] for v in A)) + '}' for A in s), ' pairs (last added first):', ' ; '.join(t + ':' + ','.join('-'.join((nm[g.edges[e][0][0]], g.edges[e][0][1], nm[g.edges[e][1][0]])) for e in sorted(es)) for t, es in ps))
    print('k=%d: %d graphs with a second projection; nested terms:' % (k, n), dict(tot))
