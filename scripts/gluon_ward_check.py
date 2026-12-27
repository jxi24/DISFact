"""Study gluon channel, items 1, 2: Ward identity off shell, per-graph growth, closed-form traces.
Pass: (a) |k.(A1+A2)| / |k.A1| < 1e-9; (b) M^{++}-only target: graphs grow like Q^2 (slope in Q^2 0.9..1.1), sum has |slope| < 0.15;
(c) sum(M) = sum(M~) to 1e-6 relative for arbitrary M; (d) on-shell traces = closed forms to 1e-8."""
import sys, os; sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gluon_fusion_lib import *
rng = np.random.default_rng(1); x = .2; m2 = 1.
k = lc(.5, -.9, (.4, -.3)); print('k^2 =', dot(k, k))
P, q = kin(x, 50., m2); K = k + q; s = dot(K, K); print('s', s)
# (a) build an on-shell decay by the same frame as hard()
def decay(k, q, c, ph):
    K = k + q; s = dot(K, K); ez = k - dot(k, K) / s * K; ez /= sqrt(-dot(ez, ez)); fr = [K / sqrt(s), ez]
    for t in (1, 2):
        v = np.eye(6)[t]
        for f in fr: v = v - dot(v, f) / dot(f, f) * f
        fr.append(v / sqrt(-dot(v, v)))
    p2 = K / 2 + sqrt(s) / 2 * (c * ez + sqrt(1 - c * c) * (.8 * np.cos(ph) * fr[2] + .8 * np.sin(ph) * fr[3] + .6 * np.eye(6)[4])); return (K - p2)[None], p2[None]
p1, p2 = decay(k, q, .3, .7); A, B = amps(p1, p2, k, q); kl = k[:4] * g6[:4]
S = lambda a: np.einsum('ij,amjk,kl,m->ail', sl(p1)[0], a[0], sl(p2)[0], kl)
print('(a) WI: |A1+A2|/|A1| =', np.abs(S(A[0]) + S(A[1])).max() / np.abs(S(A[0])).max())
nb = np.array([1, 0, 0, 1.]) / sqrt(2)                   # vector with only a plus component: M^{++} = 1
mods = {'M++ only': np.outer(nb, nb)}
u = rng.normal(size=(3, 4)); mods['arbitrary PSD'] = u.T @ u
def cons(M, k):                                          # projector making k_mu M^{mu nu} = 0
    kk = k[:4]; Pj = np.eye(4) - np.outer(kk, kk * g6[:4]) / dot(k, k); return Pj @ M @ Pj.T
mods['k.M=0'] = cons(mods['arbitrary PSD'], k)
for nm, M in mods.items():
    print('==', nm, ' M++ = %.3f  trT M = %.4f  trT M~ = %.4f' % (np.array([1, 0, 0, 1]) @ M @ np.array([1, 0, 0, 1]) / 2, trT(M), trT(tilde(M, k))))
    for i in (1, 2):
        row = []
        for Q2 in (1e2, 1e3, 1e4):
            h = hard(k, M, x, Q2, m2, 0., i=(i,))[i]; ht = hard(k, tilde(M, k), x, Q2, m2, 0., i=(i,))[i]
            row.append((h[0, 0], h[0, 1], h[1, 0], h[1, 1], h.sum(), ht.sum(), ht[0, 0], ht[0, 1])); print('  F%d Q2=%7.0f  11 %.5g 12 %.5g 21 %.5g 22 %.5g | sum %.8g  sum(M~) %.8g | M~: 11 %.4g 12 %.4g' % ((i, Q2) + row[-1]))
        print('     slopes in Q2: 11 %.3f  sum %.3f' % tuple(np.log10(abs(row[-1][j] / row[-2][j])) for j in (0, 4)))
# (d)
print('(d) on-shell closed forms')
for e in (0., -.2, .3):
    Q2 = 7.; xi = .5; z = x / xi; kh = lc(xi, 0.); qh = lc(-x, Q2 / 2 / x); d = 4 - 2 * e
    # transverse average with d-2: M^{jj} over 2 physical dims, H_T isotropic after sphere average
    M = np.diag([0, .5, .5, 0]); n, w = sphere(e); s = Q2 * (1 - z) / z
    for yy in (.13, .6):
        c = 2 * yy - 1; K = kh + qh; ez = kh - dot(kh, K) / s * K; ez /= sqrt(-dot(ez, ez)); E = np.eye(6)
        nv = n[:, :1] * E[1] + n[:, 1:2] * E[2] + n[:, 2:] * E[4]; p2 = K / 2 + sqrt(s) / 2 * (c * ez + sqrt(1 - c * c) * nv)
        T = np.einsum('abcn,n->c', traces(K - p2, p2, kh, qh, kh, M, d), w).real; yb = yy * (1 - yy)
        f1 = 4 * ((1 - e) * (1 / yb - 2) - 2 * z * (1 - z) / yb - 2 * e); print('  eps %.1f y %.2f  -g: %.10f %.10f   kk/s: %.10f %.10f' % (e, yy, T[0], f1, T[1] / s, 4 / (1 - e)))
