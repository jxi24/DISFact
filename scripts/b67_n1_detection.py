"""B67, N1g: on which labellings of the N1 skeletons does the canonical routing [GE.7] give a [GE.19a] entry?

Transliteration of Canon.isRoot, bfsStep/bfsFrom/quarkSeed/bfsSeed/bfs and isTree (Graphs/GraphExpr.lean). An entry exists iff
the vertex triangle (lines 5-8, 4-12 resp. 7-8, 6-12, and 10-13) is a fundamental cycle, i.e. two of its three lines are on the tree.
"""
import itertools, random
from fractions import Fraction
S = {
 'L': dict(vtx=[0,0,0,0,1,1,2,2,3,3,3,4,4,4], pair=[9,11,7,6,12,8,3,2,5,0,13,1,4,10], phot=(1,2), tri=(5,4,10)),
 'R': dict(vtx=[0,0,0,0,1,1,2,2,3,3,3,4,4,4], pair=[5,4,9,11,1,0,12,8,7,2,13,3,6,10], phot=(1,2), tri=(7,6,10)),
}
GLUE = (10, 13)
def tree(s, sV, sH):
    """up half-edge (skeleton label) of each skeleton vertex on the labelling (sV, sH)."""
    order = sorted(range(14), key=lambda h: sH[h])
    vtx, pair = s['vtx'], s['pair']
    root = min(s['phot'], key=lambda v: sV[v])
    vis = {root: None}
    off = lambda h: vtx[h] != 0 and vtx[pair[h]] != 0
    for allowed in (lambda h: h not in GLUE and off(h), off, lambda h: True):
        for _ in range(5):
            for h in order:
                if allowed(h) and vtx[h] not in vis and vtx[pair[h]] in vis: vis[vtx[h]] = h
    return vis
def detected(s, sV, sH):
    up = set(tree(s, sV, sH).values())
    return sum((h in up) or (s['pair'][h] in up) for h in s['tri']) == 2
if __name__ == '__main__':
    I5, I14 = list(range(5)), list(range(14)); sw = [0,2,1,3,4]; rev = I14[::-1]
    for n, s in S.items():
        print(n, 'id', detected(s, I5, I14), ' swap', detected(s, sw, I14), ' id,rev', detected(s, I5, rev), ' swap,rev', detected(s, sw, rev))
        cur = 1 if n == 'L' else 2                      # corrected photon vertex
        good = [0]*5; good[cur] = 0; good[3-cur] = 1    # corrected vertex first
        assert all(detected(s, good, random.sample(I14, 14)) for _ in range(20000))
        bad = [0]*5; bad[cur] = 1; bad[3-cur] = 0       # other photon vertex first: exact count over the relevant half-edges
        dead = [h for h in range(14) if s['vtx'][h] == 3-cur or (s['vtx'][h] == 0 and s['vtx'][s['pair'][h]] != 3-cur)]
        rel, fixed = [h for h in range(14) if h not in dead], dead   # dead: never first to reach a new vertex
        n = k = 0
        for o in itertools.permutations(rel):           # 10! orders; the root's own two half-edges never record anything
            n += 1; k += detected(s, bad, dict(zip(o + tuple(fixed), I14)))
        f = Fraction(k, n)
        print('   corrected vertex first: all detected; other photon vertex first:', f, ' total p =', Fraction(1, 2)*(1 + f))
