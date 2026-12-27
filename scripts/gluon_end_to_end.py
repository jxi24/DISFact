"""Study gluon channel, items 4, 6, 7: MS-bar kernel, end-to-end [P4] at k = 2 for the gluon channel, k^2 -> 0 behaviour.
Pass: (a) (C_bare + 2 S P/eps) -> textbook with error halving when eps halves; (b) region sum(eps) - Sum C x f -> 0, halving with eps;
(c) exact F_i(eps=0, Q) - Sum C x f (renormalized, eps = 0) falls with slope in Q^2 <= -0.8; (d) more xi nodes change exact/C x f by < 1e-3 of D or 1e-5."""
import sys, os; sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gluon_fusion_lib import *
import gluon_fusion_lib as L
Pqg = lambda z: 2 * TF * (z * z + (1 - z)**2)                                            # coefficient of a_s, per quark
Cms = lambda z, Q2, i: (4 * TF * ((z * z + (1 - z)**2) * np.log(Q2 * (1 - z) / z) + 8 * z * (1 - z) - 1) if i == 2
                        else 2 * TF * ((z * z + (1 - z)**2) * np.log(Q2 * (1 - z) / z) + 4 * z * (1 - z) - 1))   # mu = 1
c0 = {1: 1., 2: 2.}
print('(a) MS-bar kernel: C_bare + c0 S_eps P_qg/eps - textbook')
for i in (1, 2):
    for z in (.3, .85): print('  F%d z %.2f:' % (i, z), ' '.join('%.3e' % (Cbare(z, 40., e, i) + c0[i] * Seps(e) * Pqg(z) / e - Cms(z, 40., i)) for e in (-.02, -.01, .01)))
# 4x4 engine at eps = 0
Gm = np.array([np.kron(sz, s0)] + [np.kron(1j * sy, s) for s in (sx, sy, sz)]); GL4 = Gm * g6[:4, None, None]; g4 = g6[:4]
S4 = lambda v: np.einsum('...m,mab->...ab', v[..., :4], GL4)
def hard0(k, M, x, Q2, m2, step=.45, cut=8., nphi=6):
    P, q = kin(x, Q2, m2); K = k + q; s = dot(K, K); ez = k - dot(k, K) / s * K; ez = ez / sqrt(-dot(ez, ez)); fr = [K / sqrt(s), ez]
    for t in (1, 2):
        v = np.eye(6)[t]
        for f in fr: v = v - dot(v, f) / dot(f, f) * f
        fr.append(v / sqrt(-dot(v, v)))
    t, wt = trap(.5 * np.log(Q2 / m2 + 10) + cut, step); c = np.tanh(t); s2 = 1 / np.cosh(t)**2
    ph = 2 * pi * np.arange(nphi) / nphi; nv = np.cos(ph)[:, None] * fr[2] + np.sin(ph)[:, None] * fr[3]
    p2 = (.5 * K + .5 * sqrt(s) * (c[:, None, None] * ez + np.sqrt(s2)[:, None, None] * nv[None])).reshape(-1, 6); W = np.repeat(wt * s2 / 2 / nphi, nphi)
    p1 = K - p2; r1 = k - p2; r2 = p1 - k; R1 = S4(r1) / dot(r1, r1)[:, None, None]; R2 = S4(r2) / dot(r2, r2)[:, None, None]
    X = lambda R, a, b: (a[None, :, None] @ R[:, None, None] @ b[None, None, :])         # n, a, b
    A = X(R1, Gm, Gm) + X(R2, Gm, Gm).transpose(0, 2, 1, 3, 4)                           # al, mu
    B = X(R1, Gm, Gm).transpose(0, 2, 1, 3, 4) + X(R2, Gm, Gm)                           # al, nu (reversed)
    Le = S4(p1)[:, None, None] @ A @ S4(p2)[:, None, None]; Ml = M * np.outer(g4, g4); BM = np.einsum('naoij,mo->namij', B, Ml)
    Tr = np.einsum('namij,namji->na', Le, BM); Pl = (P * g6)[:4]
    LP = np.einsum('namij,a->nmij', Le, Pl); BP = np.einsum('namij,a->nmij', BM, Pl); met = W @ (Tr @ -g4).real; pp = W @ np.einsum('nmij,nmji->n', LP, BP).real
    out = []
    for i in (1, 2): a, b = split(4, P, q, Q2, i); out.append(.5 * TF * (a * met + b * pp))
    return np.array(out)
kt = lc(.5, -.9, (.4, -.3)); Mt = tilde(np.outer([1.2, .3, -.5, 1.1], [1.2, .3, -.5, 1.1]), kt); a = hard(kt, Mt, .2, 1e3, 1., 0.)
print('4x4 engine vs 8x8:', hard0(kt, Mt, .2, 1e3, 1.) / np.array([a[1].sum(), a[2].sum()]) - 1)
# models: spectator mass MX, V = (xi^2 m^2 + xi (MX^2 - m^2) + kT^2)/(1-xi)
x = .2; m2 = 1.; P = lc(1., .5)
def mom(xi, k2T, MX2, ph):
    V = -(xi * m2 - (xi * MX2 + k2T) / (1 - xi)); return lc(xi, (-V + k2T) / 2 / xi, (sqrt(k2T) * np.cos(ph), sqrt(k2T) * np.sin(ph))), V
def MA(k, V): J = (2 * P - k)[:4]; return np.outer(J, J) / (1 + V)**2
def MB(k, V):
    J = P[:4] + .5 * k[:4] + np.array([0, .4, 0, 0]); H = P[:4] - .3 * k[:4] + np.array([0, .1, .3, 0]); return (np.outer(J, H) + np.diag([0, .5, .2, 0])) / (1 + V)**2
kn, kw = np.polynomial.laguerre.laggauss(3)
modA = ('A scalar spectator, k.M=0', MA, [(a / 2, 1., 0., b) for a, b in zip(kn, kw)])
modB = ('B arbitrary, k.M!=0, not rotation invariant', MB, [(a / 2, mx, 2 * pi * (j + .2) / 4, b * c / 4) for a, b in zip(kn, kw) for mx, c in ((1.3, .6), (2.4, .4)) for j in range(4)])
def grid(lo, n):
    t, w = np.polynomial.legendre.leggauss(n); t = (t + 1) / 2; return lo + (1 - lo) * t * t, w * (1 - lo) * t
prof = lambda xi: (1 - xi)**3
def exact(a):
    mod, Q2, n, pts = {'A': modA, 'B': modB}[a[0]], a[1], a[2], a[3]; F = 0
    for k2T, MX2, ph, w in pts:
        q = kin(x, Q2, m2)[1]; lo, hi = x, .9
        S = lambda xi: dot(mom(xi, k2T, MX2, ph)[0] + q, mom(xi, k2T, MX2, ph)[0] + q)
        for _ in range(60): md = (lo + hi) / 2; lo, hi = (md, hi) if S(md) < 0 else (lo, md)
        for xi, wx in zip(*grid(hi, n)): k, V = mom(xi, k2T, MX2, ph); F = F + w * wx * prof(xi) * hard0(k, tilde(mod[1](k, V), k), x, Q2, m2)
    return F / np.array([1, x])
def par(nm, Q2, n):
    pts = {'A': modA, 'B': modB}[nm][2]; return sum(pool.map(exact, [(nm, Q2, n, [p]) for p in pts], chunksize=1))
import multiprocessing as mp; pool = mp.get_context('fork').Pool(4)
_c = {}
def points(mod, e, n):
    key = (mod[0], e, n)
    if key not in _c:
        _c[key] = [(x / xi, w * wx * prof(xi), trT(tilde(mod[1](k, V), k)), pdfq(k, mod[1](k, V), x, e).sum()) for k2T, MX2, ph, w in mod[2] for xi, wx in zip(*grid(x, n)) for k, V in [mom(xi, k2T, MX2, ph)]]
    return _c[key]
def regions(mod, Q2, e, n, i):
    """({T} term, bare quark pdf, Z x f_g, C_ms x f_g)"""
    r = np.zeros(4)
    for z, W, m, f in points(mod, e, n): r += W * np.array([m * Cbare(z, Q2, e, i), f, -m * Seps(e) * Pqg(z) / e, m * Cms(z, Q2, i)])
    return r
for mod in (modA, modB):
    print('model', mod[0])
    for i in (1, 2):
        ep, em = regions(mod, 100., 1e-3, 24, i), regions(mod, 100., -1e-3, 24, i); fq = .5 * (ep[1] + ep[2] + em[1] + em[2]); lim = lambda r: r[3] + c0[i] * fq
        row = []
        for e in (.1, .05, .025, -.1, -.05): r = regions(mod, 100., e, 24, i); row.append(r[0] + c0[i] * r[1] - lim(ep))
        print('  (b) F%d: Sum C x f = %.6f (f_q %.5f); region sum(eps) - it, eps=.1,.05,.025,-.1,-.05:' % (i, lim(ep), fq), ' '.join('%.2e' % v for v in row))
    D = []; nx = 14 if mod is modA else 9
    for Q2 in (1e2, 1e3, 1e4):
        ex = par(mod[0][0], Q2, nx); cf = []
        for i in (1, 2): ep, em = regions(mod, Q2, 1e-3, 24, i), regions(mod, Q2, -1e-3, 24, i); cf.append(ep[3] + c0[i] * .5 * (ep[1] + ep[2] + em[1] + em[2]))
        D.append(ex - cf); print('  (c) Q2 %6.0f exact F1 %.6f F2/x %.6f   C x f %.6f %.6f   D %.2e %.2e' % ((Q2,) + tuple(ex) + tuple(cf) + tuple(D[-1])))
    print('      slopes', np.log10(abs(D[1] / D[0])), np.log10(abs(D[2] / D[1])))
print('(d) model A Q2=1e3, 22 xi nodes:', par('A', 1e3, 22), ' C x f with 40 nodes, F2/x:', sum(regions(modA, 1e3, s, 40, 2)[3] + 2 * sum(regions(modA, 1e3, s, 40, 2)[1:3]) for s in (1e-3, -1e-3)) / 2)
print('k^2 -> 0 of the ladder PDF, renormalized, mu = 1 (x=.2, xi=.5, kT=0): V phi against 8 T_F y z k.M.k, y = 1 - z = .6')
vec = np.array([1.2, .3, -.5, .2])
for nm in ('arbitrary', 'conserved'):
    for V in (1e-1, 1e-2, 1e-3, 1e-4):
        k = lc(.5, -V, (0., 0.)); kl = k[:4] * g4; J = vec if nm == 'arbitrary' else vec - P[:4] * (vec @ kl) / (P[:4] @ kl); M = np.outer(J, J); Mt = tilde(M, k)
        ph = sum(pdfq(k, Mt, .2, s)[0, 0] - trT(Mt) * Seps(s) * Pqg(.4) / s for s in (1e-3, -1e-3)) / 2; print('  %s V %.0e  V*phi %.5f  8 T_F y z k.M.k %.5f' % (nm, V, V * ph, 8 * TF * .24 * (kl @ M @ kl)))
