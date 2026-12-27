"""Study gluon channel, items 3, 5: exact graph sum - region terms, pointwise in the gluon momentum k.
D_i = h_i(k)/w_i - [ M~jj C_i(x/xi, eps) + c0 phi_q(k) ],  w = 1 (F1), x (F2), c0 = 1 (F1), 2 (F2): q + qbar.
First criterion (local slope in Q^2 <= -0.9 + |eps|) was wrong: 6 of 12 lines failed it, with slopes -0.55 .. -0.69.  The predicted
form is Q^2 D = A (Q^2)^{-eps} + B + O(m^2/Q^2) with A ~ -B ~ 1/eps (poles of the next power cancel), so the local slope is slower.
Second criterion: A, B fitted at the two largest Q2 predict D at the smallest within 10 percent.  With Q2 = 1e3, 1e4, 1e5 and Gauss
nodes in artanh(c) all F2 lines passed and all F1 lines failed.  Final run: same criterion, trapezoidal rule instead, Q2 = 1e4, 1e5, 1e6, and
kinematics boosted to components O(Q) (without the boost, rounding errors of the final-state momenta spoil Q2 >= 1e5).
Both triples are printed.  One F1 line (eps = -0.35) fails on the upper triple only: there Q2*D at 1e6 needs D to 1e-9 of the exact value.
Controls (must NOT fall): {T} with M^jj instead of M~jj; PDF without the Wilson-line graphs (the regions missing in RG.5)."""
import sys, os; sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gluon_fusion_lib import *
rng = np.random.default_rng(1); x = .2; m2 = 1.; k = lc(.5, -.9, (.4, -.3)); xi = .5
u = rng.normal(size=(3, 4)); M1 = u.T @ u; J = np.array([1.2, .3, -.5, 1.1]); M2 = np.outer(J, J) + rng.normal(size=(4, 4)) * .2
kk = k[:4]; Pj = np.eye(4) - np.outer(kk, kk * g6[:4]) / dot(k, k); M3 = Pj @ M1 @ Pj.T; QQ = (1e3, 1e4, 1e5, 1e6)
print('M~ of the k.M=0 target minus M~ of the arbitrary one it came from: %.1e' % abs(tilde(M3, k) - tilde(M1, k)).max())
for e in (-.2, -.35):
    for nm, M in (('arbitrary PSD', M1), ('current-like, non-symmetric', M2)):
        Mt = tilde(M, k); f = pdfq(k, M, x, e); ft = pdfq(k, Mt, x, e); H = [hard(k, Mt, x, Q2, m2, e, step=.25) for Q2 in QQ]
        print('eps %.2f %s: phi(M) 11 %.5f 12 %.5f 21 %.5f sum %.8f | phi(M~) 11 %.8f, Wilson %.0e' % (e, nm, f[0, 0], f[0, 1], f[1, 0], f.sum(), ft[0, 0], abs(ft[0, 1])))
        for i in (1, 2):
            w = x if i == 2 else 1.; c0 = 2. if i == 2 else 1.; r = []
            for Q2, h in zip(QQ, H):
                h = h[i].sum() / w; C = Cbare(x / xi, Q2, e, i)
                r.append((h, h - trT(Mt) * C - c0 * ft.sum(), h - trT(M) * C - c0 * f.sum(), h - trT(Mt) * C - c0 * f[0, 0]))
            r = np.array(r); q = np.array(QQ); pr = []
            for j in (0, 1):                                                            # fit on Q2[j+1], Q2[j+2], predict Q2[j]
                A = np.linalg.solve(np.stack([q[j + 1:j + 3]**-e, np.ones(2)], 1), (r[:, 1] * q)[j + 1:j + 3]); v = (A[0] * q[j]**-e + A[1]) / q[j] / r[j, 1]; pr.append('%.3f %s' % (v, 'PASS' if abs(v - 1) < .1 else 'FAIL'))
            print('   F%d exact %.4f %.4f %.4f %.4f  Q2*D %.4f %.4f %.4f %.4f  predicted/actual at 1e3: %s, at 1e4: %s | controls at 1e6: Mjj %.3g, no Wilson %.3g' % ((i,) + tuple(r[:, 0]) + tuple(r[:, 1] * q) + tuple(pr) + (r[3, 2], r[3, 3])))
print('convergence of exact, relative (F1, F2):')
h0 = hard(k, tilde(M1, k), x, 1e5, m2, -.2)
for st, ct in ((.3, 11.), (.4, 14.), (.5, 11.)): h = hard(k, tilde(M1, k), x, 1e5, m2, -.2, step=st, cut=ct); print('   step %.1f cut %g:' % (st, ct), ' '.join('%.1e' % (h[i].sum() / h0[i].sum() - 1) for i in (1, 2)))
