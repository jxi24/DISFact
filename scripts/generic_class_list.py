#!/usr/bin/env python3
"""List the DIS and PDF cut graphs at g_s power k <= 2 by the leg content of the target (#387, test run (c)).
Predicates: p4_k2_classify.py ([G.16], [G.20], [G.21]), with Q-TLEG [G.20c].  Classes up to relabelling, flavour names, Hermitian and
(DIS) charge conjugation.  Usage: python3 scripts/generic_class_list.py [k ...] [-v]   (default 0 1 2)
Columns: legs L/R; c = components without the target; L = loops + counterterms; zero = support/colour (paper rules of p4_k2_classify);
reg = classes with a region [RG.5]; free = classes that have a collinear set if the clauses on the TARGET legs (one quark, no ghost) are dropped.
Completeness check: legs = k + 2c - 2L for every DIS graph (Euler), asserted."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p4_k2_classify as P
from collections import Counter, defaultdict

VAL = {P.CUR: 2, P.CTC: 2, P.OP: 2, P.QQG: 3, P.GGG: 3, P.G4: 4, P.GH: 3, P.CTQ: 2, P.CTG: 2, P.CTGH: 2, P.EIK: 3}


def comps(g):
    left, n = set(range(1, g.n)), 0
    while left:
        left -= g.reach(min(left), lambda e: 0 not in (e[0][0], e[1][0])); n += 1
    return n


def loops(g):
    """loops of the graph without the target, plus one per counterterm (all have order one here)"""
    inner = sum(0 not in (e[0][0], e[1][0]) for e in g.edges)
    return inner - (g.n - 1) + comps(g) + sum(x in (P.CTC, P.CTQ, P.CTG, P.CTGH) for x in g.kinds)


def nlegs(g): return sum(0 in (e[0][0], e[1][0]) for e in g.edges)


def content(g):
    s = Counter()
    for f, _, _ in P.tlegs(g): s['q' if P.isq(f) else 'c' if f[0] in 'cC' else 'g'] += 1
    return ' '.join('%d%s' % (s[x], x) for x in 'qgc' if s[x])


def free_region(g):
    """a collinear set that fails [RG.5] only in the target-leg clauses (both are tested by hiding the target's legs)"""
    out = []
    for A in P.subsets(g):
        if P.region_fail(g, A) in ('target_one_quark', 'target_no_ghost'):
            att = P.attachments(g, A)
            out.append((A, [f for f, _, _ in att]))
    return out


def row(gs, verbose, dis):
    r, z, reg, fr = 0, Counter(), 0, 0
    for g, m in gs:
        w = P.wall_zero(g)
        if w: z[w] += 1
        a = dis and bool(P.regions(g)); b = dis and bool(free_region(g))
        reg += a and not w; fr += b and not w
        if verbose and not w: print('        x%d %s %s%s' % (m, 'REG ' if a else 'FREE' if b else '    ', P.show(g)[0], ''))
    return len(gs), dict(z), reg, fr


if __name__ == '__main__':
    v = '-v' in sys.argv
    for k in [int(a) for a in sys.argv[1:] if a.isdigit()] or [0, 1, 2]:
        for op in (None, 'q0', 'g'):
            dis = op is None
            G = {c: g for c, g in P.enumerate_graphs(k, dis, op).items() if not P.leg_correction(g)}
            orb = P.orbits(G) if dis else [(g, 1) for g in G.values()]
            print('== k=%d %s: %d classes, %d up to mirror and charge conjugation' % (k, 'DIS' if dis else 'PDF ' + op, len(G), len(orb)))
            t = defaultdict(list)
            for g, m in orb:
                if dis: assert nlegs(g) == k + 2 * comps(g) - 2 * loops(g), P.show(g)
                lr = P.legname(g)
                t[content(g), comps(g), loops(g)].append((g, m))
            for key, gs in sorted(t.items()):
                n, z, reg, fr = row(gs, v, dis)
                print('   %-8s c=%d L=%d  n=%d zero=%s nonzero=%d reg=%d free=%d  %s' % (*key, n, z, n - sum(z.values()), reg, fr,
                      dict(Counter(P.legname(g) for g, _ in gs if not P.wall_zero(g)))))
