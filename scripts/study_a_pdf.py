#!/usr/bin/env python3
"""[P4.h10.c]: quark PDF graphs at k = 2 with the current rules ([G.21] with [G.20c]), evaluator scope, zeros, DIS partners.
Run: python3 -I scripts/study_a_pdf.py       (NOTES/study-p4k2-matching.md; enumeration from p4_k2_classify.py)"""
import importlib.util, os
from collections import Counter, defaultdict
s = importlib.util.spec_from_file_location('P', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p4_k2_classify.py'))
P = importlib.util.module_from_spec(s); s.loader.exec_module(P)
P.RG5B = True
top = lambda g: frozenset(v for v in range(g.n) if g.kinds[v] not in (P.OP, P.EIK))
def nn(g): return any(g.kinds[a] == P.EIK == g.kinds[b] and f == 'g' for (a, f), (b, _) in g.edges)
for k in (1, 2):
    dis = defaultdict(list)
    for g in P.enumerate_graphs(k, True).values():
        if P.leg_correction(g): continue
        for A in P.regions(g):
            att = P.attachments(g, A); q = any(P.isq(f) for f, _, _ in att)
            hp = sum(P.POWER[g.kinds[v]] for v in range(g.n) if v not in A)
            if hp == sum(f == 'g' for f, _, _ in att) - (0 if q else 2):
                nm = P.show(g); dis[P.content(g, A)].append('{%s} of %s' % (','.join(sorted(nm[1][v] for v in A)), nm[0]))
    for op in ('q0', 'Q0', 'g'):
        gs = [g for g in P.enumerate_graphs(k, False, op).values() if not P.leg_correction(g)]
        live = [g for g in gs if P.pdf_chain(g, op)]
        print('k = %d op %s: kept %d, in the scope of [GE.E32] %d' % (k, op, len(gs), len(live)))
        if op != 'q0': continue
        print('  out of scope, by vertices and legs:', dict(Counter(('+'.join(sorted(x for x in g.kinds if x not in (P.T, P.OP))),
              'partner' if dis.get(P.content(g, top(g))) else 'no partner') for g in gs if not P.pdf_chain(g, op))))
        for g in live:
            print('  %s   legs %s  %s%s%s' % (P.show(g)[0], P.legname(g), P.wall_zero(g) or '', ' n.n=0' if nn(g) else '', ' loops %d' % P.cycles_off_target(g)))
            for d in dis.get(P.content(g, top(g)), []): print('       <- ' + d)
