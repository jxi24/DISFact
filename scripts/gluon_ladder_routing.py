"""Check [GE.7b7] on the fusion ladder. Run with python3 scripts/gluon_ladder_routing.py.

Only the relative order of the two currents affects the root. The quark passes
see only the eight quark half-edges. Once all four vertices are reached, only
the first of the two target half-edges can add a parent. There is exactly one
target chord, so its orientation and position in the chord list do not affect
which cut line has a nonzero target coefficient.
"""
from itertools import permutations
from math import factorial

import p4_k2_classify as p


def labels(g):
    fields = [f for edge in g.edges for _, f in edge]
    quarks = [i for i, f in enumerate(fields) if p.isq(f)]
    target = [i for i, (v, _) in enumerate(h for edge in g.edges for h in edge) if v == 0]
    currents = [v for v, kind in enumerate(g.kinds) if kind in p.PHOTON]
    assert len(quarks) == 8 and len(target) == len(currents) == 2

    class Order:
        def shuffle(self, indices):
            if len(indices) == g.n:
                a, b = currents
                indices[a], indices[b] = roots
            else:
                for i, rank in zip(quarks, ranks):
                    indices[i] = quarks[rank]
                a, b = target
                indices[a], indices[b] = ends

    order = Order()
    for roots in permutations(currents):
        for ends in permutations(target):
            for ranks in permutations(range(8)):
                yield p.labelled(g, order)


def main():
    p.FULL_BLOB = True
    [(g, A)] = [(g, A) for g, _ in p.orbits(p.enumerate_graphs(2, True))
                if p.legname(g) == 'g/g' for A in p.regions(g) if len(A) == 3]
    for first in (False, True):
        result = p.hard_cut_scope(g, A, A, quark_first=True, photon_first=first, labels=labels(g))
        print(f'Photon priority {first} — {result}', flush=True)
        if first:
            assert result == {'hard': 4 * factorial(8)}
        else:
            assert result['collinear'] > 0


if __name__ == '__main__':
    main()
