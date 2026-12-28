#!/usr/bin/env python3
"""Graph list of NOTES/design-gluon-pdf.md section 2: gluon operator, orders 0, 1, 2. Run: python3 scripts/gluon_pdf_graphs.py (3 s).
Reasons: support (the cut would carry the wrong sign of the plus momentum), zero (colour or n.n = 0, tested numerically),
A+ (vanishes when the target gluons have no plus component)."""
import sys, os
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gluon_pdf_lib import *
r = np.random.default_rng(2)
B = r.normal(size=(4, 4)) + 1j * r.normal(size=(4, 4)); M = B @ B.conj().T; Mj = M.copy(); Mj[0] = -Mj[3]; Mj[:, 0] = -Mj[:, 3]


def size(g, cs, M):
    V = Val(g, cs); k, p = lc(1.3, -.45, .4, -.3), lc(.4, .3, .7, -.2)
    T = [n for n, e in enumerate(g.edges) if 0 in (e[0][0], e[1][0])]
    fx = {}
    for n in T:
        (a, _), (b, _) = g.edges[n]; w = b if a == 0 else a
        fx[n] = k * ((1 if a == 0 else -1) * (1 if g.sides[w] else -1))
    try: V.route(fx); return abs(V.value(Pair(M, legs(g) != 'g/g'), den=False, eta=.1))
    except AssertionError: pass
    for n in [i for i, e in enumerate(g.edges) if i not in T and e[0][1][0] in 'gqQ']:
        try: V.route({**fx, n: p}); break
        except AssertionError: pass
    return abs(V.value(Pair(M, legs(g) != 'g/g'), den=False, eta=.1))


for basis, con in (('contact basis (B44 (a))', True), ('single endpoint (Collins (7.52))', False)):
    print('==', basis)
    for k in (0, 1, 2):
        rows = defaultdict(Counter); keep = []
        for g, cs in enumerate_gluon(k, contacts=con):
            l = legs(g)
            if C.support_zero(g): why = 'support'
            elif l in ('g/g', 'q/q~', 'q~/q'):
                if any(x == C.GH for x in g.kinds): why = 'zero'                     # f^{acc}
                elif size(g, cs, M) < 1e-9: why = 'zero'
                elif l == 'g/g' and size(g, cs, Mj) < 1e-9: why = 'A+'
                else: why = 'KEPT'; keep.append((l, len(cs), g))
            else: why = 'tree, several legs' if len(l.replace('~', '')) > 3 else 'ghost legs'
            rows[l][why] += 1
        print(' order', k, 'classes', sum(sum(c.values()) for c in rows.values()))
        for l, c in sorted(rows.items()): print('    %-12s %s' % (l, dict(c)))
        for l, nc, g in keep: print('      kept %s contacts=%d |Aut|=%d  %s' % (l, nc, C.aut(g), C.show(g)[0]))
