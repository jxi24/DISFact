"""B103, H5 `integrable` at N1: power of k^- in int dl^- d^2l_T |F - s| (xi = 1, loop model, not the Lean evaluator).

Lines 0: l, 1: k - l, 2: p - l (p = k + q); fixed l^-, l^+ by its lone pole, s = ray subtraction [G.35s.d9] with the
compensator C of the sigma average ([GE.E30a], Dirac/projector weights set to 1). One k^+ (T = atom), all external
invariants spacelike, 0 < k^- < p^-. Units: everything divided by -2 pi i. Numerators: '++' = L1^+ L2^+, 'cov' = L1.L2.
(0) validation at two points: pole value against direct l^+ quadrature at finite i0; ray coefficients against F at large
    l_T; int dl^- C against the exact closed form of b103_n1e_loss.py.
(1) I_abs = int |F - s|, I_noC = int |F - s| with C = 0, S = signed int (F - s), S_noC = signed with C = 0; local powers.
(2) the piece 0 < l^- < k^-, |l_T| < 1 alone, for F and for F - s: is the growth at finite l_T?
(3)-(5) k^- -> 0-, p^- -> 0, and the p2 vertex kinematics (p on shell).
S is resolved only to about 1e-4 I_abs (phi grid near l^- = k^-, l_T = k_T).
"""
import sys

import numpy as np

KP, QP, PM, KT, MU = .3, -.9, 2., np.array([.7, .4]), 1.1
KT2 = KT @ KT
PPL = np.array([0, KP, KP + QP])
PT = np.array([[0, 0], KT, KT])


def lone(m, x):
    up = [j for j in range(3) if m[j] > x]
    return (up[0], 1) if len(up) == 1 else ([j for j in range(3) if j not in up][0], -1)


def F(num, m, x, v, extra=0., eta=0.):
    """Pole value at l^- = x, physical transverse v (..., 2), extra-dimensional l_eps^2 = extra."""
    r, sg = lone(m, x)
    mu = m - x
    M = [((PT[j] - v)**2).sum(-1) + extra - 1j*eta if eta else ((PT[j] - v)**2).sum(-1) + extra for j in range(3)]
    L = [PPL[j] - PPL[r] + M[r]/(2*mu[r]) for j in range(3)]
    D = 1.
    for j in range(3):
        if j != r:
            D = D*(2*L[j]*mu[j] - M[j])
    return sg*numer(num, L, mu, v, extra)/(2*mu[r]*D)


def numer(num, L, mu, v, extra):
    if num == '++':
        return L[1]*L[2]
    return L[1]*mu[2] + L[2]*mu[1] - ((PT[1] - v)*(PT[2] - v)).sum(-1) - extra


def mul(a, b):
    return [a[0]*b[0], a[0]*b[1] + a[1]*b[0], a[0]*b[2] + a[1]*b[1] + a[2]*b[0]]


def ray(num, m, x, w, sig):
    """Coefficients of 1, 1/lam, 1/lam^2 of F at |l_T| = lam, v = sqrt(1 - sig) lam w, l_eps^2 = sig lam^2."""
    r, sg = lone(m, x)
    mu, a, one = m - x, np.sqrt(1 - sig), np.ones(len(w))
    M = [[one, -2*a*(w @ PT[j]), PT[j] @ PT[j]*one] for j in range(3)]              # / lam^2
    L = [[M[r][0]/(2*mu[r]), M[r][1]/(2*mu[r]), M[r][2]/(2*mu[r]) + PPL[j] - PPL[r]] for j in range(3)]
    if num == '++':
        N = mul(L[1], L[2])                                                        # / lam^4
    else:                                                                          # / lam^2, shifted below
        N = [L[1][i]*mu[2] + L[2][i]*mu[1] for i in range(3)]
        dot = [one, -a*(w @ (PT[1] + PT[2])), PT[1] @ PT[2]*one]                   # a^2 + sig = 1
        N = [N[i] - dot[i] for i in range(3)]
    for j in range(3):
        if j != r:
            D = [2*L[j][i]*mu[j] - M[j][i] for i in range(3)]
            i0 = 1/D[0]
            i1 = -D[1]*i0**2
            N = mul(N, [i0, i1, -(D[2]*i0 + D[1]*i1)*i0])
    c = [sg*n/(2*mu[r]) for n in N]
    return c if num == '++' else [0*one, 0*one, c[0]]


NPH = int(sys.argv[1]) if len(sys.argv) > 1 else 96
PH = (np.arange(NPH) + .5)*2*np.pi/NPH
W = np.stack([np.cos(PH), np.sin(PH)], -1)
SG = np.array([0, .25, .5, .75])


def comp(num, m, x):
    """C = -int_0^1 dsig/sig (G(sig) - G(0)), G polynomial of degree <= 3 in sigma."""
    G = np.array([ray(num, m, x, W, s)[2].mean() for s in SG])
    c = np.linalg.solve(np.vander(SG, 4, increasing=True), G)
    return -sum(c[i]/i for i in (1, 2, 3))


gx, gw = np.polynomial.legendre.leggauss(20)


def nodes(edges):
    e = np.asarray(edges, float)
    h = (e[1:] - e[:-1])/2
    return (h[:, None]*gx + (e[1:] + e[:-1])[:, None]/2).ravel(), (h[:, None]*gw).ravel()


LX, LWT = nodes([-16, -9, -6, -4.5, -3.5, -2.75, -2, -1.5, -1, -.5, 0, .5, 1, 2, 3, 4.5, 6, 8])       # log |l_T|
LAM = np.exp(LX)
VOL = (LWT*LAM**2)[:, None]*(2*np.pi/NPH)
V = LAM[:, None, None]*W[None]


def inner(num, m, x):
    f = F(num, m, x, V)
    a0, a1, a2 = ray(num, m, x, W, 0.)
    C = comp(num, m, x)
    d0 = f - a0 - a1/LAM[:, None] - a2/(LAM[:, None]**2 + MU**2)
    d = d0 + np.pi*C*(MU**2/(np.pi*(LAM**2 + MU**2)**2))[:, None]
    near = (LAM < 1)[:, None]*VOL
    return np.array([(abs(d)*VOL).sum(), (abs(d0)*VOL).sum(), (d*VOL).sum(), (d0*VOL).sum(), C,
                     (abs(f)*near).sum(), (abs(d)*near).sum()])


def edges_x(lo, hi, h):
    """Breakpoints on (lo, hi), clustered geometrically (from h) at both ends."""
    g, t, left = hi - lo, h, []
    while t < g/2:
        left.append(t)
        t *= 4
    return [lo] + [lo + t for t in left] + [hi - t for t in left[::-1]] + [hi]


def run(num, km, pm):
    """Contributions of the l^- interval next to the vanishing momentum, and of the other one."""
    m = np.array([0, km, pm])
    pts = np.sort(m)
    out = []
    for lo, hi in zip(pts, pts[1:]):
        x, w = nodes(edges_x(lo, hi, 1e-4*min(pts[1] - pts[0], pts[2] - pts[1])))
        out.append((hi - lo, sum(wi*inner(num, m, xi) for xi, wi in zip(x, w))))
    out.sort(key=lambda u: u[0])
    return out[0][1], out[1][1]


def validate():
    km = .5
    m, eta = np.array([0, km, PM]), .3
    for x, phi in ((.2, .7), (1.3, 2.1)):
        for num in ('++', 'cov'):
            vs = [t*np.array([np.cos(phi), np.sin(phi)]) for t in (1.5, 4.)]
            n = 400000
            th = (np.arange(n) + .5)*np.pi/n - np.pi/2
            lp = 50*np.tan(th)
            q = []
            for v in vs:
                L, mu = [PPL[j] - lp for j in range(3)], m - x
                D = 1.
                for j in range(3):
                    D = D*(2*L[j]*mu[j] - ((PT[j] - v)**2).sum() + 1j*eta)
                q.append(numer(num, L, mu, v, 0.)/D*50/np.cos(th)**2)
            quad = (q[0] - q[1]).sum()*np.pi/n/(-2j*np.pi)
            pole = F(num, m, x, vs[0], eta=eta) - F(num, m, x, vs[1], eta=eta)
            print('(0) l^-=%.1f %s F(1.5)-F(4): quadrature %s pole %s' % (x, num, np.round(quad, 7), np.round(pole, 7)))
            w = W[5:6]
            a = ray(num, m, x, w, .4)
            big = [F(num, m, x, np.sqrt(.6)*la*w, .4*la**2)[0] for la in (300., 600.)]
            res = [abs(b - a[0][0] - a[1][0]/la - a[2][0]/la**2)*la**2 for b, la in zip(big, (300., 600.))]
            print('    ray remainder * lam^2 at lam = 300, 600:', np.round(res, 6), ' (must halve or be small); A =', a[2][0])


def table(name, num, kms, momenta, kp, pp):
    global PPL
    PPL = np.array([0, kp, pp])
    old = None
    print(name, num)
    for e in kms:
        km, pm = momenta(e)
        a, b = run(num, km, pm)
        t = a + b
        print('  %.0e  I_abs %.4g  I_noC %.4g  S %.4g  S_noC %.5g  pi int C %.5g (exact %.5g) ; other l^- interval: I_abs %.3g ;'
              ' |l_T|<1: |F| %.4g |F-s| %.4g' % (e, t[0], t[1], t[2], t[3], np.pi*t[4],
                                               np.pi*KT2/(8*km*pm) if num == '++' else 0, b[0], a[5], a[6]))
        if old is not None:
            print('         powers of 1/|k^-|: I_abs %.3f  I_noC %.3f  |F|near %.3f  |F-s|near %.3f' % tuple(
                np.log10(abs(u/o)) for u, o in ((t[0], old[0]), (t[1], old[1]), (a[5], old[2]), (a[6], old[3]))))
        old = (t[0], t[1], a[5], a[6])
        sys.stdout.flush()


if __name__ == '__main__':
    validate()
    K4 = (1e-1, 1e-2, 1e-3, 1e-4)
    for num in ('++', 'cov'):
        table('(1,2) k^- -> 0+, p^- = 2:', num, K4, lambda e: (e, PM), KP, KP + QP)
    table('(3) k^- -> 0-, p^- = 2:', '++', K4[1:3], lambda e: (-e, PM), KP, KP + QP)
    table('(4) p^- -> 0+, k^- = 2:', '++', K4[1:3], lambda e: (PM, e), KP + QP, KP)
    table('(5) p2 vertex: p^2 = 0 (cut quark), k^- -> 0+:', '++', K4[1:3], lambda e: (e, PM), .7, KT2/(2*PM))
