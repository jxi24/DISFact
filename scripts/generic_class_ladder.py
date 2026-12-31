"""#387 A.1: ladder graph (one cut: quark + gluon), limit eps -> 0 of  E - T_{T} - U_{T,x,y}  for the targets of generic_class_lib.

In units g^2 pi/4: E = 2 < N/(S^2)^2 > (mean over the two-body phase space of K = k + q), S = k - l, p = S + q, V = 2(S.tau) S - S^2 tau,
  metric mode N = p.V,  P^mu P^nu mode N = p.P V.P - P^2 p.V/2; F1, F2 by `photonSplit` with P^2 = m^2 and x_N.
Regions (NOTES/plan-nonvacuity.md 6.L):  leading  (xi-x)/xi^2 (ln(s^/M) - 1 + z^2 t/M) + (P P mode) x/xi^2;
  small and k_T components: only the gluon-in-PDF region,  (xi-x)/xi^2 2x^2/M  and  -(xi-x)/xi^2 2 x z t/M.   M = z(1-z)u, z = x/xi.
Usage: generic_class_ladder.py target x [n]      prints remainder/(weight f(x)) for F1, F2; components lead, small, k_T; controls.
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_class_lib as L                                          # noqa: E402

QS = (4., 16., 64., 256.)


def dot(a, b):
    return a[0]*b[1] + a[1]*b[0] - a[2]*b[2] - a[3]*b[3]


def exact(xi, u, t, x, Q, gz, gw):
    """[mode, comp, ...] mean of N/(S^2)^2 times 2; xi, u, t flat arrays with s > 0."""
    Q2, xn = Q*Q, L.xnacht(x, Q)
    km, kt = (t - u)/(2*xi), np.sqrt(t)
    q = (-xn, Q2/(2*xn))
    k = (xi, km, kt, 0*xi)
    K = (xi + q[0], km + q[1], kt, 0*xi)
    s = 2*K[0]*K[1] - t
    kK = (Q2 + s - u)/2
    B = np.sqrt(kK**2 + s*u)
    lo = u*Q2/(u + kK + B)                                             # smallest -S^2
    lam = np.log1p(2*B/lo)
    dr = [(s*a - kK*b)/B for a, b in zip(k, K)]
    cr = (k[1]*K[2] - k[2]*K[1], k[2]*K[0] - k[0]*K[2], k[0]*K[1] - k[1]*K[0])
    e = (cr[1], cr[0], -cr[2])                                         # normal to the plane of k, K: |e.e| = B^2
    del cr
    out = 0.
    rs = np.sqrt(np.maximum(s, 0))/2
    # unit vectors normal to k, K: in-plane one (longitudinal, x) and y-hat; rotate the azimuth between them
    en = np.sqrt(np.maximum(-(2*e[0]*e[1] - e[2]**2), 1e-300))
    e = [a/en for a in e]
    for z, w in zip(gz, gw):
        X = lo*np.exp(lam*z)
        omc = (X - lo)/B                                               # 1 - cos
        c, sn = 1 - omc, np.sqrt(np.maximum(omc*(2 - omc), 0))
        jac = w*lam/(2*B)/X                                            # dc/2 / X^2, dX = X lam dz
        for sg in (1, -1):
            h = sg*rs*sn/np.sqrt(2.)
            l = [K[j]/2 + c*dr[j]/2 + h*e[j] for j in range(3)]
            S = [k[j] - l[j] for j in range(3)]
            p = (S[0] + q[0], S[1] + q[1], S[2])
            SP, pP = S[0]/2 + S[1], p[0]/2 + p[1]
            for j, (St, pt, tP) in enumerate(((S[1], p[1], .5), (S[0], p[0], 1.), (-S[2]*kt, -p[2]*kt, 0.))):
                pV = St*(Q2 - X) + X*pt
                VP = 2*St*SP + X*tP
                if np.isscalar(out):
                    out = np.zeros((2, 3) + xi.shape)
                out[0, j] += jac*pV
                out[1, j] += jac*(pP*VP - pV/2)
    return out                                                         # two azimuths: factor 2 * 1/2


def region(xi, u, t, x, Q):
    """[term, comp]: 0 T+U metric, 1 T in the PP mode, 2 T finite part alone, 3 U alone (scale mu = 1)."""
    z = x/xi
    M, c, sh = z*(1 - z)*u, (xi - x)/xi**2, Q*Q*(xi - x)/x
    o = 0*xi
    Uf = z*z*t/M
    return np.array([[c*(np.log(sh/M) - 1 + Uf), c*2*x*x/M, -c*2*x*z*t/M],
                     [x/xi**2, o, o],
                     [c*np.log(sh), o, o],
                     [c*(-np.log(M) - 1 + Uf), c*2*x*x/M, -c*2*x*z*t/M]])


def run(name, x, Q, n=6, nz=16, split=False):
    """rows F1, F2; columns lead, small, k_T, [lead without T, lead without U, E lead, small without U, k_T without U]."""
    gz, gw = np.polynomial.legendre.leggauss(nz)
    gz, gw = (gz + 1)/2, gw/2
    Q2, xn = Q*Q, L.xnacht(x, Q)
    (u, uw), (t, tw) = L.ut_grid(name, n)
    a, aw = L.nodes([0, 1e-6, 1e-4, 3e-3, .03, .15, .4, .7, .9, .985, .999, 1], n)
    b, bw = L.nodes([0, .03, .3, 1], n)
    W = L.weights(x, Q)
    ex, rg, far = np.zeros((2, 3)), np.zeros((4, 3)), np.zeros((2, 3))
    for ui, wi in zip(u, uw):
        A, T = a[:, None], t[None, :]
        ut = ui
        for _ in range(12 if name == 'gap' else 1):                    # xe: s = 0; for gap ui is w, u = (w + xi^2 + t)/(1 - xi)
            xe = np.clip(xn*((Q2 + ut) + np.sqrt((Q2 - ut)**2 + 4*Q2*t))/(2*Q2), x, 1.)
            if name == 'gap':
                ut = (ui + xe**2 + t)/np.maximum(1 - xe, 1e-9)
        seg = [(xe, 1 - xe, a, aw), (x, xe - x, b, bw)]
        for st, ln, v, vw in seg:
            xi = np.minimum(st + ln*v[:, None]*np.ones_like(T), 1 - 1e-13)
            U = ui*np.ones_like(xi)
            ww = np.pi/(2*xi)*wi*tw*vw[:, None]*ln
            if name == 'gap':
                U, ww = (ui + xi**2 + T)/(1 - xi), ww/(1 - xi)
            TT = T*np.ones_like(xi)
            f = ww*L.phi(name, xi, U, TT, x)
            m = f > 1e-22
            if not m.any():
                continue
            f, xi, U, TT = f[m], xi[m], U[m], TT[m]
            rg += (region(xi, U, TT, x, Q)*f).sum(-1)
            s = 2*(xi - xn)*((TT - U)/(2*xi) + Q2/(2*xn)) - TT
            m = (s > 1e-12) & ((TT - U)/(2*xi) + Q2/(2*xn) > 0)
            if m.any():
                val = exact(xi[m], U[m], TT[m], x, Q, gz, gw)*f[m]
                ex += val.sum(-1)
                far += (val*(U[m] + TT[m] > Q2/4)).sum(-1)
    fx = L.density(name, x, x)
    E = W @ ex/fx
    c3 = np.array([1., 3.])[:, None]
    R = (rg[0] + c3*rg[1])/fx
    rem = E - R
    return rem, dict(noT=E[:, 0] - rg[3, 0]/fx, noU=E[:, 0] - (rg[2, 0] + c3[:, 0]*rg[1, 0])/fx, noUsmall=E[:, 1], noUkt=E[:, 2],
                     E=E[:, 0], far=(W @ far/fx)[:, 0])


if __name__ == '__main__':
    name, x = sys.argv[1], float(sys.argv[2])
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    qs = [float(v) for v in sys.argv[4].split(',')] if len(sys.argv) > 4 else QS
    old = None
    print('ladder, target %s, x = %g, n = %d; f(x) = %.4g' % (name, x, n, L.density(name, x, x)))
    for Q in qs:
        r, c = run(name, x, Q, n, nz=2*n + 6)
        pw = np.full((2, 3), np.nan) if old is None else np.log(abs(old[1]/r))/np.log(Q/old[0])
        old = (Q, r)
        for i in (0, 1):
            print(' Q=%4.0f F%d  rem lead %+.3e small %+.3e k_T %+.3e  powers %5.2f %5.2f %5.2f | E %.3f no T %+.3f no U %+.3f; no U: small %+.3f'
                  ' k_T %+.3f | E from u+t>Q^2/4 %.1e' % (Q, i + 1, *r[i], *pw[i], c['E'][i], c['noT'][i], c['noU'][i], c['noUsmall'][i],
                                                        c['noUkt'][i], c['far'][i]))
        sys.stdout.flush()
