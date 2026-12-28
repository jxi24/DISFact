#!/usr/bin/env python3
"""Issue #266: the {T} region terms of the reversed interference and struck-line graphs against those of the graphs (numerics, no proof).
Run: python3 -I scripts/antiquark_real_region.py      (numpy; a few seconds)

Claim: as in antiquark_ladder_region.py, for the lists {T} (interference a, b and struck line) and {T,x}, {T}{T,x} (interference, x the
quark-gluon vertex at the target): preIntegrandD on R(G) with target T equals the one on G with the target T^c.

ACCEPTANCE CRITERION (written before the first run, not to be changed afterwards).  PASS needs all of:
 (S) the projected loops, pairs and K marks agree at every step, and the cut positions are (a, b) and (4 - b, 4 - a);
 (N) 3 labellings of each graph, 2 random points, 3 complex d, F1 and F2, with a regulated transverse direction: relative difference
     below 1e-9; every list has a nonzero value on both graphs for at least one of F1, F2;
 (C) controls, each with a relative mismatch above 1e-3 on at least one list of each of the three graphs: target T in place of T^c
     ("same"), one C left out ("oneC"), quark lines left of the cut of R(G) read against the flow ("flow").
The vertices are not covered: their region terms are proved for both flows ([P4.h13.reg.e14.h], [P4.h13.reg.g5]).
"""
import os, random, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import antiquark_ladder_region as B
A, P, C = B.A, B.P, B.C
NAMES = ('interference a', 'interference b', 'struck line')

def main():
    rng = random.Random(2661); nr = np.random.default_rng(2661); fails = set(); worst = 0.; big = {}; ctl = {}; found = {}
    for q in [g for g in P.enumerate_graphs(2, True).values() if not P.leg_correction(g)]:
        for vp, vtx, fld, pair, kinds, sides in [P.labelled(q, rng) for _ in range(3)]:
            g = A.Lab(vtx, fld, pair, kinds, sides, {vp[v] for a in P.regions(q) for v in a}); hs = g.chain()
            if hs is None or A.name(g) not in NAMES or not g.left(g.pair[hs[0]]): continue
            n = A.name(g); found[n] = found.get(n, 0) + 1; r = g.rev(); T = g.vtx[hs[0]]
            x = [v for v in (g.vtx[hs[1]], g.vtx[hs[4]]) if g.kinds[v] == P.QQG]
            assert len(x) == (0 if n == 'struck line' else 1)
            S = {'T': {T}, 'X': {T, *x}}
            for _ in range(2):
                pt = A.Term(g, rng, 'twobody', rng.uniform(.25, .75), dreg=True); pt.eta = .37; pt.L = pt.L + nr.normal(size=pt.L.shape)
                amp = nr.normal(size=(4, 4)) + 1j * nr.normal(size=(4, 4)); tc = C.T @ amp @ C.T
                for l in (['T'] if not x else ['T', 'X', 'TX']):
                    t, u = B.Reg(g, pt), B.Reg(r, pt)
                    for s in reversed(l):
                        if (t.approx(S[s]) != u.approx(S[s])).any() or t.pairs != u.pairs or t.K != u.K: fails.add('data %s %s' % (n, l))
                    for d in [4 - 2 * e for e in (.3 + .2j, -.41 + .07j, .013 - .3j)]:
                        a, sa, ca = B.value(t, d, tc); b, sb, cb = B.value(u, d, amp, anti=True)
                        if sorted((4 - j, 4 - i) for i, j in ca) != sorted(cb): fails.add('cuts %s %s' % (n, l))
                        for i in (0, 1):
                            m = max(abs(a[i]), abs(b[i])); sm = m < 1e-12 * max(sa, sb); e = 0 if sm else abs(a[i] - b[i]) / m
                            worst = max(worst, e); big[n, l] = max(big.get((n, l), 0), 0 if sm else min(abs(a[i]), abs(b[i])))
                            if e > 1e-9: fails.add('value %s %s F%d' % (n, l, i + 1))
                            for w, aa in (('same', amp), ('oneC', C.T @ amp), ('flow', tc)):
                                v1 = B.value(t, d, aa)[0][i]; v2 = B.value(u, d, amp, w, True)[0][i]; mm = max(abs(v1), abs(v2))
                                if mm > 1e-12 * max(sa, sb) and abs(v1 - v2) / mm > 1e-3: ctl.setdefault((w, n), set()).add(l)
    print('labelled graphs', found, ' worst relative difference %.1e' % worst)
    print('largest value', {k: float('%.3g' % v) for k, v in big.items()}); print('controls', {k: sorted(v) for k, v in ctl.items()})
    fails |= {'missing ' + n for n in NAMES if found.get(n, 0) < 3} | {'zero %s %s' % k for k, v in big.items() if v == 0}
    fails |= {'control %s %s' % (w, n) for w in ('same', 'oneC', 'flow') for n in NAMES if (w, n) not in ctl}
    print('FAIL %d: %s' % (len(fails), sorted(fails)) if fails else 'PASS'); return bool(fails)

if __name__ == '__main__':
    sys.exit(main())
