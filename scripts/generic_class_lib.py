"""#387 A: worst-case target functions for H3 `CollinearScaling`, shared by generic_class_{ladder,struck,vertex}.py (paper model).

Units P^+ = m = mu = 1.  T = phi(xi, u, t) tau-slash,  xi = k^+,  u = -k^2 >= 0,  t = k_T^2,  k^- = (t - u)/(2 xi).
phi = |amp| of the pair (quark left, antiquark right); H3 decay for two equal legs: |phi| <= C xi^(2 e - 2) (1 + u + t)^(-2 N0).
  smooth  xi (1-xi)^3 u e^(-u-t)                                              (target of the earlier study)
  gap     xi^(2e-2) w/(1+w) e^(-w-t) (1+u+t)^(-2 N0), w = (1-xi) u - xi^2 - t >= 0   (mass gap; f ~ (1-xi)^(2 N0 - 1) = (1-xi)^2.1)
  edge    xi^(2e-2) u/(1+u) (1+u+t)^(-2 N0) exp(-(1-xi) ln^2(1+u+t))          (no gap; f(1) != 0; power tail right at xi = 1)
  cusp    smooth * (1 + |xi - x0|^al)                                         (only Hoelder al, at the measured x0 = x; cusp5: al = 1/2)
e = 0.55, N0 = 1.55, al = 0.25: just inside e > 1/2, N0 > 3/2, al > 0.
"""
import numpy as np

EXP, N0, AL = .55, 1.55, .25
NAMES = ('smooth', 'gap', 'edge', 'cusp', 'cusp5')


def phi(name, xi, u, t, x0=.3):
    ok = (xi > 0) & (xi < 1) & (u > 0)
    xi, u = np.where(ok, xi, .5), np.where(ok, u, 1.)
    if name in ('smooth', 'cusp', 'cusp5'):
        v = xi*(1 - xi)**3*u*np.exp(-u - t)
        if name != 'smooth':
            v = v*(1 + np.abs(xi - x0)**(AL if name == 'cusp' else .5))
    elif name == 'gap':
        w = (1 - xi)*u - xi**2 - t
        ok = ok & (w > 0)
        w = np.where(ok, w, 0.)
        v = xi**(2*EXP - 2)*w/(1 + w)*np.exp(-w - t)*(1 + u + t)**(-2*N0)
    else:
        v = xi**(2*EXP - 2)*u/(1 + u)*(1 + u + t)**(-2*N0)*np.exp(-(1 - xi)*np.log1p(u + t)**2)
    return np.where(ok, v, 0.)


def heavy(name):
    return name in ('gap', 'edge')


def nodes(edges, n):
    g, w = np.polynomial.legendre.leggauss(n)
    e = np.asarray(edges, float)
    h = (e[1:] - e[:-1])/2
    return (h[:, None]*g + (e[1:] + e[:-1])[:, None]/2).ravel(), (h[:, None]*w).ravel()


def xnacht(x, Q):
    return 2*x/(1 + np.sqrt(1 + 4*x*x/Q**2))


def weights(x, Q):
    """photonSplit at d = 4, P^2 = 1: F_i = a_i A + b_i B, in units of the region weight (1/2, x) of A."""
    xn = xnacht(x, Q)
    Pq = Q*Q/(2*xn) - xn/2
    Pt = 1 + Pq**2/Q**2
    return np.array([[1., 1/Pt], [Pq/Pt/(2*x), 3*Pq/Pt**2/(2*x)]])


def ut_grid(name, n=6):
    """Nodes in (u, t) at fixed xi, for the ladder and the densities."""
    ue = [0, 1e-6, 1e-4, .01, .1, .4, 1, 2, 4, 8, 15, 30]
    te = [0, 1e-3, .03, .2, .7, 1.5, 3, 6, 12, 28]
    if heavy(name):
        ue = ue[:-1] + list(np.geomspace(30, 3e6, 12))
        te = te[:-1] + (list(np.geomspace(28, 3e6, 12)) if name == 'edge' else [28])
    return nodes(ue, n), nodes(te, n)


def density(name, xi, x0, n=8, ut=False):
    """f(xi) = int dk^- d^2k_T phi, for scalar xi (gap: own variable w)."""
    (u, uw), (t, tw) = ut_grid(name, n)
    U, T = u[:, None], t[None, :]
    if name == 'gap':
        U, uw = (U + xi*xi + T)/(1 - xi), uw/(1 - xi)
    w = np.pi/(2*xi)*uw[:, None]*tw[None, :]*phi(name, xi, U, T, x0)
    return (U*np.ones_like(w), w) if ut else w.sum()
