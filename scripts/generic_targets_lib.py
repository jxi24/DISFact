"""#342: vertex graph `vertexLeft`, all cuts, minus region terms, minus UV value, limit eps -> 0 (paper model, not the Lean evaluator).

Units: P^+ = 1, m = 1, xi_gauge = 1, factor g^2 C_F/(4 pi)^(2-eps) x 2 pi dropped, mu = 1. Target T = phi(k) tau-slash.
k = (xi, k^-, k_T), q = (-x, Q^2/2x, 0), K = k + q, s = K^2 >= 0, r = -k^2 >= 0.
  virtual cut   delta(s) V(eps),  real cut   -s^(-1-eps)/Gamma(1-eps) J(s; eps)   (pole at s = 0 cancels against V)
  UV value      Gamma(eps) mu^(-2 eps) B_0 delta(s)            [R.15a.3.h9], covariant A_0
  R1 (collinear part = T)            the same with k -> (xi,0,0), delta/powers of s^ = (xi-x) Q^2/x
  R2 (collinear part = T + gluon)    2 Gamma(eps) r^(-eps) z^(-1-eps) (1-z)^(1-eps) [real - virtual], tree hard part
  nested R1 < R2                     0 (scaleless; Lean: NestedForm.termEvalDBare_eq_zero)
R1, R2 are exact in eps (Beta functions); poles and finite part come from a Cauchy circle in eps.
Projections: 'g' = -g_{mu nu}/4 (Born = tree density f(x)), 'PP' = 4 x^2 P_mu P_nu / Q^2.
"""
import numpy as np
from scipy.special import gamma

MU2 = 1.


def dot(a, b):
    return a[0]*b[1] + a[1]*b[0] - a[2]*b[2] - a[3]*b[3]


def vec(*c):
    return np.array(np.broadcast_arrays(*c), float)


def tr4(ab, cd, ac, bd, ad, bc):
    return 4*(ab*cd - ac*bd + ad*bc)


def tr4v(a, b, c, d):
    return tr4(dot(a, b), dot(c, d), dot(a, c), dot(b, d), dot(a, d), dot(b, c))


def num(pr, K, tau, P, a, b, eps=0., ab=None):
    """tr[K N^mu tau gamma^nu] contracted, N = -2 b g a + 2 eps a g b, d = 4 - 2 eps. ab = a.b if given."""
    ab = dot(a, b) if ab is None else ab
    Ka, Kb, at, bt, Kt = dot(K, a), dot(K, b), dot(a, tau), dot(b, tau), dot(K, tau)
    if pr == 'g':
        t1 = tr4(Kb, at, Ka, bt, Kt, ab)
        t2 = tr4(Ka, bt, Kb, at, Kt, ab)
        return -2*(16*Kb*at - 2*eps*t1) + 2*eps*(16*Ka*bt - 2*eps*t2)
    Pa, Pb, PK, Pt, PP = dot(P, a), dot(P, b), dot(P, K), dot(P, tau), dot(P, P)

    def tr6(Pu, Pv, Ku, Kv, ut, vt):           # tr[K u P v tau P]
        return (2*Pu*tr4(PK, vt, Pv, Kt, Pt, Kv) - 2*PK*tr4(Pu, vt, Pv, ut, Pt, ab) + PP*tr4(Ku, vt, Kv, ut, Kt, ab))
    out = -2*tr6(Pb, Pa, Kb, Ka, bt, at)
    return out + (2*eps*tr6(Pa, Pb, Ka, Kb, at, bt) if np.any(eps) else 0)


def born(pr, K, tau, P, eps=0.):
    if pr == 'g':
        return -8*(1 - eps)*dot(K, tau)
    return tr4v(K, P, tau, P)


def J4(pr, k, K, tau, P, s, r, Q2):
    """Two-body average of N/(k-l)^2 at eps = 0, r > 0, s > 0 (closed form in the polar angle)."""
    kK = (Q2 + s - r)/2
    B = np.sqrt(kK**2 + s*r)
    A = -r - kK
    I0 = np.log(r*Q2/(r + kK + B)/(B - A))/(2*B)          # (A+B)(r+kK+B) = -r Q^2
    I1 = (1 - A*I0)/B
    I2 = -A*I1/B
    c3 = lambda a, b: (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
    cr = c3(k, K)                                          # covariant components (+,-,x): raise the index
    e = vec(cr[1], cr[0], -cr[2], 0*s)
    e = e/np.sqrt(np.maximum(-dot(e, e), 1e-300))
    ey = vec(0*s, 0*s, 0*s, 1 + 0*s)
    dr = (s*k - kK*K)/B

    def nn(l):
        return num(pr, K, tau, P, K - l, k - l)
    np1, nm1 = nn(K/2 + dr/2), nn(K/2 - dr/2)
    rho = np.sqrt(s)/2
    n0 = sum(nn(K/2 + sg*rho*v) for sg in (1, -1) for v in (e, ey))/4
    return n0*I0 + (np1 - nm1)/2*I1 + ((np1 + nm1)/2 - n0)*I2


gx, gw = np.polynomial.legendre.leggauss(16)


def nodes(edges, x=gx, w=gw):
    e = np.asarray(edges, float)
    h = (e[1:] - e[:-1])/2
    return (h[:, None]*x + (e[1:] + e[:-1])[:, None]/2).ravel(), (h[:, None]*w).ravel()


# y, w on the simplex: y = Y, w = (1-Y) W, geometric panels at 0
YE = np.concatenate([[0], np.geomspace(1e-10, .5, 20), [.9, .99, .999, 1]])
Y, YW = nodes(YE, *np.polynomial.legendre.leggauss(12))


def virt_plus_pole(pr, k, K, tau, P, r, Q2, s1):
    """Limit of V(eps) + s1^(-eps) J(0;eps)/(eps Gamma(1-eps)) - Gamma(eps) mu^(-2eps) B_0; k, K arrays (4, n), K^2 = 0."""
    B0 = born(pr, K, tau, P)
    ex = lambda a: a[..., None]
    y = Y
    G0 = (1 - y)*ex(r) + y*Q2
    kk, KK, tt, PP = ex(k), ex(K), ex(tau), ex(P)
    n0 = num(pr, KK, tt, PP, (1 - y)*KK, kk - y*KK)
    out = ((n0/G0*np.log(ex(s1)*y/G0))*YW).sum(-1)
    # w integrals in closed form: G = al - r w, w = 0 ... W = 1 - y; numerator n0 + n1 w + n2 w^2
    W = 1 - y
    al = W*ex(r) + y*Q2
    rho, q = ex(r)*W/al, y*Q2/al                           # 1 - rho = q
    small = rho < 1e-3
    sr = np.where(small, 1, rho)
    g1 = np.where(small, 1 + rho/2 + rho**2/3 + rho**3/4, -np.log(q)/sr)
    g2 = np.where(small, .5 + rho/3 + rho**2/4 + rho**3/5, (g1 - 1)/sr)
    nh, n1 = (num(pr, KK, tt, PP, W*KK - w*kk, (1 - w)*kk - y*KK) for w in (W/2, W))
    c1, c2 = (4*nh - n1 - 3*n0)/W, 2*(n1 + n0 - 2*nh)/W**2
    out = out - (((n0*ex(r)/G0 + c1)*W/al*g1 + c2*W**2/al*g2)*YW).sum(-1)
    lg = (W*(np.log(W) - 1 + np.log(al) + q*g1 - 1)*YW).sum(-1)
    return out + B0*(-2 - (pr == 'g') - 2*lg + np.log(MU2))


# ---------------------------------------------------------------- targets
def h(xi):
    return xi*np.clip(1 - xi, 0, None)**3


def phi_generic(xi, km, t):
    """Nonzero at k^- = 0; zero for k^2 >= 0 (H3 `spacelike`), Lipschitz there."""
    u = t - 2*xi*km
    return h(xi)*np.clip(u, 0, None)*np.exp(-np.abs(u) - t)


def phi_gap(xi, km, t):
    """Support k^- <= -xi M^2/(2(1-xi)), M = 1."""
    u = t - 2*xi*km
    return h(xi)*np.clip(-2*km*(1 - xi) - xi, 0, None)*np.exp(-np.abs(u) - t)


TX, TW = nodes([0, .3, 1, 2.5, 5, 10, 20, 34, 55, 80], *np.polynomial.legendre.leggauss(8))


def feps(phi, xi, eps):
    """int dk^- d^2k_T phi r^(-eps); xi array, eps scalar."""
    if phi is phi_generic:
        return np.pi*h(xi)/(2*xi)*gamma(2 - eps)
    v, t = TX[:, None], TX[None, :]
    X = np.asarray(xi, float)[..., None, None]
    u = t + X*(v + X)/(1 - X)
    return (h(X)*v*np.exp(-u - t)*u**(-eps)/(2*(1 - X))*np.pi*TW[:, None]*TW[None, :]).sum((-1, -2))


def exact(pr, phi, comp, x, Q, fine=1):
    """Sum over cuts minus UV value at eps -> 0. comp: '-' leading (tau^+), '+' small (tau^- = m^2), 'T' (tau_T = k_T)."""
    Q2, qm = Q*Q, Q*Q/(2*x)
    ax, aw = np.polynomial.legendre.leggauss(8*fine)
    t, tw = nodes([0, .02, .2, .7, 1.5, 3, 6, 12, 20], ax, aw)
    tot = 0.
    lo = min(30/(2*x), qm*(1 - 1e-9))
    neg = [e for e in (-lo, -.6*lo, -.3*lo, -.15*lo, -.05*lo, -.01*lo, -.001*lo, 0)]
    e8 = np.concatenate([[0], np.geomspace(1e-12, 1, 15)])
    zz, zw = nodes(e8, ax, aw)
    if phi is phi_gap:
        ke = x/(2*(1 - x))
        neg = [-lo, -.6*lo, -.3*lo, -.15*lo, -4*ke, -2*ke, -1.4*ke, -1.1*ke, -1.02*ke, -ke]
    for ti, wi in zip(t, tw):
        hi = ti/(2*x)
        km, kw = nodes(neg + [.02*hi, .2*hi, .6*hi, .9*hi, hi], ax, aw)
        pm = km + qm
        xv = x + ti/(2*pm)
        x1 = np.where(km > 0, np.minimum(1, ti/(2*np.maximum(km, 1e-300))), 1.)
        if phi is phi_gap:                                     # xi <= a/(1+a), a = -2 k^-
            x1 = np.where(km < 0, -2*km/(1 - 2*km), 0.)
        ok = (xv < x1) & (pm > 0)
        km, kw, pm, xv, x1 = (a[ok] for a in (km, kw, pm, xv, x1))
        if not len(km):
            continue
        kt = np.sqrt(ti)
        s1 = 2*(x1 - x)*pm - ti

        def mom(xi, k_m):
            o = np.ones_like(xi)
            k = vec(xi, k_m, kt*o, 0*o)
            K = vec(xi - x, k_m + qm, kt*o, 0*o)
            tau = {'-': vec(o, 0*o, 0*o, 0*o), '+': vec(0*o, o, 0*o, 0*o), 'T': vec(0*o, 0*o, kt*o, 0*o)}[comp]
            return k, K, tau, vec(o, .5*o, 0*o, 0*o)
        k, K, tau, P = mom(xv, km)
        rv = ti - 2*xv*km
        val = phi(xv, km, ti)*virt_plus_pole(pr, k, K, tau, P, rv, Q2, s1)
        n0J = J0(pr, k, K, tau, P, rv, Q2)*phi(xv, km, ti)
        s = s1[:, None]*zz
        xi = x + (s + ti)/(2*pm[:, None])
        kk = np.broadcast_to(km[:, None], xi.shape)
        k, K, tau, P = mom(xi, kk)
        r = np.maximum(ti - 2*xi*kk, 1e-14)
        val = val - ((J4(pr, k, K, tau, P, s, r, Q2)*phi(xi, kk, ti) - n0J[:, None])/zz*zw).sum(-1)
        tot += np.pi*wi*(val/(2*pm)*kw).sum()
    return tot*norm(pr, x, Q)


def J0(pr, k, K, tau, P, r, Q2):
    ex = lambda a: a[..., None]
    n0 = num(pr, ex(K), ex(tau), ex(P), (1 - Y)*ex(K), ex(k) - Y*ex(K))
    return -(n0/((1 - Y)*ex(r) + Y*Q2)*YW).sum(-1)


def norm(pr, x, Q):
    return -.25 if pr == 'g' else 4*x*x/Q**2


def beta(a, b):
    return gamma(a)*gamma(b)/gamma(a + b)


Z3 = np.array([0., .5, 1.])
V3 = np.linalg.inv(np.vander(Z3, 3, increasing=True))


def regions(pr, phi, x, Q, eps, Pm=.5):
    """(R1, UV of R1, R2) at complex eps, for tau = (1,0,0)."""
    Q2, qm = Q*Q, Q*Q/(2*x)
    P, tau = np.array([1., Pm, 0, 0]), np.array([1., 0, 0, 0])
    f = lambda xi: feps(phi, xi, 0.)
    fx = f(np.array(x))
    # virtual, k^2 = K^2 = 0
    k, K = np.array([x, 0, 0, 0]), np.array([0, qm, 0, 0])
    M = np.array([[num(pr, K, tau, P, (1 - y)*K - w*k, (1 - w)*k - y*K, eps) for w in Z3] for y in Z3])
    c = V3 @ M @ V3.T
    Be = born(pr, K, tau, P, eps)
    V = 2*(1 - eps)**2*gamma(eps)*Be*Q2**(-eps)*gamma(1 - eps)**2/gamma(3 - 2*eps)
    V -= gamma(1 + eps)*Q2**(-1 - eps)*sum(c[i, j]*gamma(i - eps)*gamma(j - eps)/gamma(i + j + 1 - 2*eps)
                                           for i in range(3) for j in range(3))

    def Jh(s):
        xi = x*(1 + s/Q2)
        k, K = vec(xi, 0*s, 0*s, 0*s), vec(xi - x, qm + 0*s, 0*s, 0*s)
        kK, tt, PP = (s + Q2)/2, tau[:, None], P[:, None]
        n = []
        for z in Z3:
            l = (s/2)*(1 - 2*z)/kK*k + z*K
            n.append(num(pr, K, tt, PP, K - l, k - l, eps, ab=kK - z*kK - s/2))
        cz = V3 @ np.array(n)
        return -sum(cz[j]*beta(j - eps, 1 - eps) for j in range(3))/(s + Q2)
    S = Q2*(1 - x)/x
    z, zw = nodes(np.concatenate([[0], np.geomspace(1e-10, .1, 10), [.3, .6, .9, 1]]))
    s = S*z
    j0 = Jh(np.array([0.]))[0]
    real = (s**(-1 - eps)*(f(x*(1 + s/Q2))*Jh(s) - fx*j0)*zw*S).sum() - fx*j0*S**(-eps)/eps
    R1 = x/Q2*(fx*V - real/gamma(1 - eps))
    UV = x/Q2*fx*gamma(eps)*MU2**(-eps)*born(pr, K, tau, P)
    # collinear gluon
    fe = lambda xi: feps(phi, xi, eps)
    fex = fe(np.array(x))
    zz = z*(1 - x)
    A = (zz**(-1 - eps)*((1 - zz)**(-eps)*fe(np.minimum(x/(1 - zz), 1 - 1e-15)) - fex)*zw*(1 - x)).sum() - fex*(1 - x)**(-eps)/eps
    A -= fex*beta(-eps, 2 - eps)
    R2 = Be*x/Q2*2*gamma(eps)*A
    n = norm(pr, x, Q)
    return np.array([R1, UV, R2])*n


def laurent(fun, rad=.2, n=24):
    """Coefficients eps^-2, eps^-1, eps^0 of fun on a circle."""
    e = rad*np.exp(2j*np.pi*(np.arange(n) + .5)/n)
    v = np.array([fun(z) for z in e])
    return np.array([(v*(e**(-p))[:, None]).mean(0).real for p in (-2, -1, 0)])
