"""#342, tasks 1 and 4: remainder of the vertex graph at eps -> 0 for several Q, with controls. Argument: generic or gap (default both)."""
import sys

import numpy as np

from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_targets_lib as G                                        # noqa: E402

X = .3
QS = (4., 8., 16., 32., 64., 128.)
if __name__ == '__main__':
    for name, phi in (('generic', G.phi_generic), ('gap', G.phi_gap)):
        if len(sys.argv) > 1 and name != sys.argv[1]:
            continue
        f0 = float(G.feps(phi, np.array(X), 0.))
        for pr in ('g', 'PP'):
            print('== target %s, projection %s, tree density f(x) = %.5g; all numbers divided by f(x)' % (name, pr, f0))
            old, tab = None, []
            for Q in QS:
                reg = G.laurent(lambda e: G.regions(pr, phi, X, Q, e))/f0
                pole = reg[:2, 0] - reg[:2, 1] + reg[:2, 2]
                ex = [G.exact(pr, phi, c, X, Q)/f0 for c in '-+T']
                er = abs(G.exact(pr, phi, '-', X, Q, fine=2)/f0 - ex[0]) if Q in (16., 128.) else np.nan
                rf = reg[2, 0] - reg[2, 1] + reg[2, 2]
                row = np.array([ex[0] - rf, ex[1], ex[2], ex[0], ex[0] - reg[2, 0] + reg[2, 1], ex[0] - reg[2, 2]])
                print(' Q=%3.0f  lead: E-R1-R2 %+.4e | small comp %+.4e | k_T comp %+.4e || controls: no regions %+.4f, no R2 %+.4f,'
                      ' no R1 %+.4f | region poles 1/e^2 %.0e (R1 alone %.2g) 1/e %.0e (R1 alone %.2g) | quad err of E %.0e'
                      % (Q, *row, pole[0], reg[0, 0], pole[1], reg[1, 0], er))
                if old is not None:
                    print('        powers of 1/Q: ' + ' '.join('%.2f' % v for v in np.log2(abs(old/row))))
                old = row
                tab.append(row[:3])
                sys.stdout.flush()
            lg, q2 = np.log(np.array(QS)), np.array(QS)**2
            for n, L in zip(('lead', 'small', 'k_T'), np.array(tab).T):
                c = np.polyfit(lg[1:5], L[1:5]*q2[1:5], 2)
                print('   Q^2 L (%s) = %.3g + %.3g ln Q + %.3g ln^2 Q fitted on Q = 8..64; at Q = 128 fit %.5g, computed %.5g'
                      % (n, c[2], c[1], c[0], np.polyval(c, lg[5]), L[5]*q2[5]))
