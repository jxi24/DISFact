#!/usr/bin/env python3
"""List the region terms (graph, A) of the kept k = 2 DIS graphs (`IsDIS` with [G.20c], regions with [RG.5b])
grouped up to Hermitian and charge conjugation and flavour renaming.  Usage: python3 scripts/p4_k2_class_list.py [k]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p4_k2_classify as P
from collections import Counter, defaultdict

P.RG5B = True
k = int(sys.argv[1]) if len(sys.argv) > 1 else 2
dis = {c: g for c, g in P.enumerate_graphs(k, True).items() if not P.leg_correction(g)}
pdf = defaultdict(list)
for op in ('q0', 'Q0', 'g'):
    for g in P.enumerate_graphs(k, False, op).values():
        if not P.leg_correction(g):
            A = frozenset(v for v in range(g.n) if g.kinds[v] not in (P.OP, P.EIK))
            pdf[P.content(g, A)].append((op, g))
tot, noreg = 0, Counter()
for g in dis.values():
    if not P.regions(g):
        noreg[tuple(sorted({P.region_fail(g, A) for A in P.subsets(g)}))] += 1
rows = []
for g, mult in P.orbits(dis):
    for A in P.regions(g):
        att = P.attachments(g, A)
        nk = sum(f == 'g' for f, _, _ in att) - (0 if any(P.isq(f) for f, _, _ in att) else 2)
        hp = sum(P.POWER[g.kinds[v]] for v in range(g.n) if v not in A)
        txt, nm = P.show(g)
        rows.append((hp - nk, len(A), txt, mult, [nm[v] for v in sorted(A)], P.legname(g), P.dis_chain(g),
                     P.wall_zero(g), P.insertion(g), len(pdf[P.content(g, A)]) if hp == nk else None,
                     P.hard_cut_scope(g, A, frozenset(v for B in P.regions(g) for v in B), quark_first=True)))
        tot += mult
rows.sort(key=lambda r: (r[0], -r[1], r[2]))
print('kept graphs %d, with region %d, region terms (orbits weighted) %d, orbit rows %d'
      % (len(dis), sum(bool(P.regions(g)) for g in dis.values()), tot, len(rows)))
for i, r in enumerate(rows, 1):
    print('%2d H-loops=%d mult=%d A={%s} legs=%s chain=%s zero=%s onshell=%s pdf=%s cut=%s\n     %s'
          % (i, r[0] // 2, r[3], ','.join(r[4]), r[5], r[6], r[7], r[8], r[9], r[10], r[2]))
print('no region:', *noreg.items(), sep='\n  ')
