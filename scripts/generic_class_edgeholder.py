"""#387 A.5: ladder graph for a target whose Hoelder constant blows up like exp((1-xi)^(-a)) at xi -> 1 (H3 `holder` puts no bound on it).

phi = min(1, u exp((1-xi)^(-a))) e^(-u-t), 0 < xi <= 1.  1. Kernels at one point for k^2 -> 0: the exact graph E and the PDF region U have 1/|k^2|
each, the difference E - T - U does not.  2. U alone, cut at xi <= 1 - d: grows without limit for a >= 1 as d -> 0 (tau^+ part, z^2 t/M term).
3. U alone at eps < 0 (xi integral up to 1): grows like |eps|^(1/a - 1) as eps -> 0, so it has no Laurent expansion at eps = 0.
"""
import sys
from pathlib import Path

import numpy as np
from scipy.special import exp1

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_class_ladder as D                                       # noqa: E402
import generic_class_lib as L                                          # noqa: E402

X = .3
gz, gw = np.polynomial.legendre.leggauss(40)
print('1. kernels at xi = 0.9, t = 1 (lead F1 | k_T F1)')
for Q in (16., 64.):
    for u in (1e-1, 1e-3, 1e-5, 1e-7):
        a = [np.array([v]) for v in (.9, u, 1.)]
        E = (L.weights(X, Q) @ D.exact(*a, X, Q, (gz + 1)/2, gw/2)[..., 0])[0]
        r = D.region(*a, X, Q)[..., 0]
        R = r[0] + r[1]
        print('  Q=%3.0f u=%.0e  E %+.4e  T+U %+.4e  diff %+.3e | E %+.4e  U %+.4e  diff %+.3e' % (Q, u, E[0], R[0], E[0] - R[0], E[2], R[2], E[2] - R[2]))
c = lambda xi: (xi - X)/xi**2*(X/xi)/(1 - X/xi)*np.pi/(2*xi)           # z^2 t/M term, t integrated
print('2. int_x^(1-d) dxi of the U term')
for a in (.5, 1., 2.):
    out = []
    for d in (1e-1, 1e-2, 1e-3, 1e-4):
        v, w = L.nodes(np.geomspace(d, 1 - X, 30), 10)
        g = v**(-a)
        I = np.where(g < 600, exp1(np.exp(-np.minimum(g, 600))) + np.exp(np.minimum(g, 600))*(1 - np.exp(-np.exp(-np.minimum(g, 600)))) - np.exp(-np.exp(-np.minimum(g, 600))), g - .5772)
        out.append((c(1 - v)*I*w).sum())
    print('  a = %.1f: d = 1e-1 ... 1e-4: ' % a + ' '.join('%.4g' % o for o in out))
print('3. the same with u^(-1-eps), eps < 0, up to xi = 1')
for a in (.5, 1., 2.):
    out = []
    for e in (1e-1, 1e-2, 1e-3, 1e-4):
        v, w = L.nodes(np.concatenate([[0], np.geomspace(1e-12, 1 - X, 60)]), 10)
        g = v**(-a)                                                    # int_0^inf u^(e-1) min(1, C u) e^(-u) du, leading for C >> 1
        I = (1 - np.exp(-e*g))/e - .5772 + np.exp(-e*g)
        out.append((c(1 - v)*I*w).sum())
    print('  a = %.1f: |eps| = 1e-1 ... 1e-4: ' % a + ' '.join('%.4g' % o for o in out))
print('4. coefficient c(xi, Q) of 1/|k^2| in E - T - U, t integrated with e^(-t); F1, times Q^2: lead, small, k_T | same for U alone, no Q^2')
t, tw = L.nodes([0, .01, .1, .5, 1, 2, 4, 8, 16], 8)
for xi in (.9, .99, .999):
    for Q in (16., 64., 256.):
        a = (xi + 0*t, 1e-7 + 0*t, t)
        E = np.einsum('m,mjk->jk', L.weights(X, Q)[0], D.exact(*a, X, Q, (gz + 1)/2, gw/2))
        r, f = D.region(*a, X, Q), tw*np.exp(-t)*1e-7
        print('  xi=%.3f Q=%3.0f ' % (xi, Q), *('%+.3f' % v for v in Q*Q*((E - r[0] - r[1])*f).sum(-1)), '|', *('%+.3f' % v for v in (r[3]*f).sum(-1)))
