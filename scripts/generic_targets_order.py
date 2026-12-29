"""#342, task 2 and method checks at one outer point (k^+, k_T): (a) closed forms, (b) Lean order l^- -> l_T -> l^+ against
Feynman parameters, (c) eta -> 0 at Re eps < 0 (Lean, `limCont`) against eps -> 0 first, (d) pole left if the real cut has the default value 0."""
import sys
from pathlib import Path

import numpy as np
from scipy.special import gamma

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_targets_lib as G                                        # noqa: E402
num, dot, born, vec = G.num, G.dot, G.born, G.vec

Q2, x, xi, kt2 = 25., .3, .3076, .6                                    # -k^2 = 1.9 at K^2 = 0
qm, kt = Q2/(2*x), np.sqrt(kt2)
P = np.array([1, .5, 0, 0])
TAU = {'-': np.array([1., 0, 0, 0]), '+': np.array([0., 1, 0, 0])}


U0 = 1e-13


def point(s):
    Km = (s + kt2)/(2*(xi - x))
    return np.array([xi, Km - qm, kt, 0]), np.array([xi - x, Km, kt, 0])


R0 = kt2 - 2*xi*(kt2/(2*(xi - x)) - qm)
S1 = R0*(xi - x)/xi                                                    # k^2 = 0 there: end of the support in s


def feyn(pr, tau, eps, eta=0.):
    """Bare vertex at K^2 = 0, propagators + i eta, Re eps < 0."""
    k, K = point(0.)
    r = -dot(k, k)
    y, yw = G.nodes(np.concatenate([[0], np.geomspace(1e-8, .5, 12), [.9, .99, 1]]))
    u, uw = G.nodes(np.concatenate([[0] if eta else [], np.geomspace(U0, .5, 34), [.9, .99, .999, 1]]))
    yy, W = y[:, None], (1 - y)[:, None]
    w = W*u
    M2 = w*((1 - yy - w)*r + yy*Q2) - 1j*eta
    ex = lambda v: v[:, None, None]
    n = num(pr, ex(K), ex(tau), ex(P), (1 - yy)*ex(K) - w*ex(k), (1 - w)*ex(k) - yy*ex(K), eps)
    f = 2*(1 - eps)**2*gamma(eps)*born(pr, K, tau, P, eps)*M2**(-eps) - gamma(1 + eps)*n*M2**(-1 - eps)
    out = (f*W*uw*yw[:, None]).sum()
    return out if eta else out + tail(pr, tau, eps, y, yw, r, k, K, U0)


def tail(pr, tau, eps, y, yw, r, k, K, u0):
    """0 < u < u0 of the w integral at eta = 0, in closed form."""
    ex = lambda v: v[:, None]
    n0 = num(pr, ex(K), ex(tau), ex(P), (1 - y)*ex(K), ex(k) - y*ex(K), eps)
    G0 = (1 - y)*r + y*Q2
    return -(gamma(1 + eps)*n0*G0**(-1 - eps)*((1 - y)*u0)**(-eps)/(-eps)*yw).sum()


def lean_order(pr, tau, eps):
    """int dl^+ [int d^(2-2eps)l_T (residue in l^-)] / (i pi^(d/2)); l_T integral in closed form by Gaussian moments, continued in eps."""
    k, K = point(0.)
    n = 2 - 2*eps
    xs, xw = np.polynomial.legendre.leggauss(40)
    f, fw = (xs + 1)/2, xw/2
    h5, l3 = np.array([-2., -1, 0, 1, 2]), np.array([0., 1, 2])
    Vh, Vl = np.linalg.inv(np.vander(h5, 5, increasing=True)), np.linalg.inv(np.vander(l3, 3, increasing=True))
    tot = 0.
    e = np.concatenate([np.geomspace(1e-9, .5, 14)])
    ed = np.concatenate([[0], e, 1 - e[::-1][1:], [1]])
    for lo, hi, reg in ((0, K[0], 1), (K[0], k[0], 2)):
        lps, lw = G.nodes(lo + (hi - lo)*ed)
        for lp, w in zip(lps, lw):
            def lm(l1, lam):                             # on-shell l^- ; lam = remaining l_T^2
                return (l1*l1 + lam)/(2*lp) if reg == 1 else k[1] - ((kt - l1)**2 + lam)/(2*(k[0] - lp))

            def mom(l1, lam):
                l = lm(l1, lam)
                l2 = 2*lp*l - l1*l1 - lam
                kl, Kl = k[0]*l + k[1]*lp - kt*l1, K[0]*l + K[1]*lp - kt*l1
                return l, l2, kl, Kl
            def den(l1, lam):
                l, l2, kl, Kl = mom(l1, lam)
                return -(l2 - 2*Kl), -((dot(k, k) + l2 - 2*kl) if reg == 1 else l2)

            def coef(j):                                 # D_j = c (l1^2 + lam) + b l1 + a
                a = den(0., 0.)[j]
                p, m = den(1., 0.)[j], den(-1., 0.)[j]
                return (p + m)/2 - a, (p - m)/2, a
            (c1, b1, a1), (c2, b2, a2) = coef(0), coef(1)
            c, b, a = f*c1 + (1 - f)*c2, f*b1 + (1 - f)*b2, f*a1 + (1 - f)*a2
            v = -b/(2*c)
            De = np.maximum(a - b*b/(4*c), 1e-300)
            sc = np.sqrt(De/c)
            H, Lm = np.meshgrid(h5, l3, indexing='ij')
            l1, lam = v[:, None, None] + sc[:, None, None]*H, (sc**2)[:, None, None]*Lm
            l, l2, kl, Kl = mom(l1, lam)
            L = vec(lp + 0*l, l, l1, 0*l)
            ex = lambda u: u[:, None, None, None]
            N = num(pr, ex(K), ex(tau), ex(P), ex(K) - L, ex(k) - L, eps, ab=dot(k, K) - kl - Kl + l2)
            C = np.einsum('ih,xhl,jl->xij', Vh, N, Vl)
            I = 0.
            for i in (0, 2, 4):
                for j in range(3):
                    m = i//2 + j
                    I = I + C[:, i, j]*(gamma(i/2 + .5)/gamma(.5)*gamma(j + (n - 1)/2)/gamma((n - 1)/2)*gamma(2 - n/2 - m))
            I = (I*np.pi**(n/2)*c**(-n/2)*De**(n/2 - 2)*fw).sum()
            tot += w*I/(2*lp if reg == 1 else 2*(k[0] - lp))
    return -2*np.pi/np.pi**(2 - eps)*tot


def phi(s):
    r = np.maximum(R0*(1 - s/S1), 0)
    return r*np.exp(-r)


def summed(pr, tau, eps, eta):
    """Virtual + real cut at fixed (k^+, k_T), T = phi(s), UV value Gamma(eps) B_0 removed; eps = 0 allowed for eta > 0."""
    k0, K0 = point(0.)
    s, sw = G.nodes(np.concatenate([[0] if eta else [], np.geomspace(U0*S1, S1, 50)]))
    c, cw = G.nodes(np.concatenate([[0], np.geomspace(1e-7, .5, 10), [.8, 1]]))          # z
    ex = lambda u: u[:, None, None]
    Km = (s + kt2)/(2*(xi - x))
    k, K = vec(xi, Km - qm, kt, 0*s), vec(xi - x, Km, kt, 0*s)
    kK, k2 = dot(k, K), dot(k, k)
    B = np.sqrt(kK**2 - s*k2)
    dr = (s*k - kK*K)/B
    cth = 1 - 2*c
    l0 = K[:, :, None]/2 + dr[:, :, None]*cth/2
    # unit spacelike vector orthogonal to k, K in the (+,-,x) space
    u = np.linalg.svd(np.stack([np.stack([k[1], k[0], -k[2]], -1), np.stack([K[1], K[0], -K[2]], -1)], 1))[2][:, 2].T
    e = vec(u[0], u[1], u[2], 0*s)
    e = e/np.sqrt(-dot(e, e))
    ey = vec(0*s, 0*s, 0*s, 1 + 0*s)
    rho = np.sqrt(np.maximum(s[:, None]*(1 - cth**2)/4, 0))

    def nn(l):
        lk = kK[:, None]/2 + cth*((s*k2 - kK**2)/B)[:, None]/2
        return num(pr, K[:, :, None], ex(tau), ex(P), K[:, :, None] - l, k[:, :, None] - l, eps, ab=kK[:, None] - lk - s[:, None]/2)
    n0 = nn(l0)
    av = sum(nn(l0 + sg*rho*v[:, :, None]) for sg in (1, -1) for v in (e, ey))/4
    n = n0 + (av - n0)*2/(2 - 2*eps)
    D = k2[:, None] + 1j*eta - kK[:, None] + B[:, None]*cth
    J = (n/D*(c*(1 - c))**(-eps)*cw).sum(-1)
    if eta or eps:
        real = -(s**(-eps)*J*phi(s)/(s - 1j*eta)*sw).sum()/gamma(1 - eps)
        if not eta:                                      # 0 < s < U0 S1 in closed form
            z0 = num(pr, ex(K0)[:, 0], ex(tau)[:, 0], ex(P)[:, 0], (1 - c)*ex(K0)[:, 0], ex(k0)[:, 0] - c*ex(K0)[:, 0], eps)
            j0 = -(z0/((1 - c)*R0 + c*Q2)*(c*(1 - c))**(-eps)*cw).sum()
            real -= j0*phi(0.)*(U0*S1)**(-eps)/(-eps)/gamma(1 - eps)
    if eps == 0:
        # eps -> 0 at fixed eta: UV pole by hand
        y, yw = G.nodes(np.concatenate([[0], np.geomspace(1e-8, .5, 12), [.9, .99, 1]]))
        uu, uw = G.nodes(np.concatenate([[0], np.geomspace(1e-16, .5, 34), [.9, .99, .999, 1]]))
        yy, W = y[:, None], (1 - y)[:, None]
        w = W*uu
        M2 = w*((1 - yy - w)*(-dot(k0, k0)) + yy*Q2) - 1j*eta
        N0 = num(pr, ex(K0), ex(tau), ex(P), (1 - yy)*ex(K0) - w*ex(k0), (1 - w)*ex(k0) - yy*ex(K0))
        V = born(pr, K0, tau, P)*(-2 - (pr == 'g') - 2*(np.log(M2)*W*uw*yw[:, None]).sum()) - (N0/M2*W*uw*yw[:, None]).sum()
        return V*phi(0.) + real
    return (feyn(pr, tau, eps, eta) - gamma(eps)*born(pr, K0, tau, P))*phi(0.) + real


def closed_limit(pr, tau):
    """The limit used in generic_targets_lib.exact, at this point."""
    k, K = point(0.)
    c = lambda v: np.array(v)[:, None]
    r = np.array([-dot(k, k)])
    s1 = S1
    v = G.virt_plus_pole(pr, c(k), c(K), c(tau), c(P), r, Q2, np.array([s1]))[0]
    j0 = G.J0(pr, c(k), c(K), c(tau), c(P), r, Q2)[0]
    s, sw = G.nodes(np.concatenate([[0], np.geomspace(1e-10, s1, 45)]))
    Km = (s + kt2)/(2*(xi - x))
    k, K = vec(xi, Km - qm, kt, 0*s), vec(xi - x, Km, kt, 0*s)
    o = np.ones_like(s)
    J = G.J4(pr, k, K, np.outer(tau, o), np.outer(P, o), s, np.maximum(-dot(k, k), 1e-12), Q2)
    return v*phi(0.) - ((J*phi(s) - j0*phi(0.))/s*sw).sum()


if __name__ == '__main__':
    print('(a) on-shell vertex of G.regions (R1 virtual) against the known form factor  -(2/e^2 + 3/e + 8 + O(e)) x Born')
    k, K = np.array([x, 0, 0, 0.]), np.array([0, qm, 0, 0.])

    def ratio(e):
        M = np.array([[num('g', K, TAU['-'], P, (1 - y)*K - w*k, (1 - w)*k - y*K, e) for w in G.Z3] for y in G.Z3])
        c = G.V3 @ M @ G.V3.T
        Be = born('g', K, TAU['-'], P, e)
        V = 2*(1 - e)**2*gamma(e)*Be*gamma(1 - e)**2/gamma(3 - 2*e)
        V -= gamma(1 + e)/Q2*sum(c[i, j]*gamma(i - e)*gamma(j - e)/gamma(i + j + 1 - 2*e) for i in range(3) for j in range(3))
        return V/Be*gamma(1 - 2*e)/gamma(1 + e)/gamma(1 - e)**2
    print('    coefficients of 1/e^2, 1/e, 1:', G.laurent(lambda e: np.array([ratio(e)]))[:, 0])
    print('(b) virtual vertex, order l^-, l_T, l^+ against Feynman parameters')
    for eps in (-1.3, -1.6):
        for pr in ('g', 'PP'):
            for t in '-+':
                a, b = lean_order(pr, TAU[t], eps), feyn(pr, TAU[t], eps)
                print('    eps %.1f proj %s tau %s: Lean order %.8g  Feynman %.8g  rel. diff %.1e' % (eps, pr, t, a, b.real, abs(a/b - 1)))
    print('(c) sum over cuts, UV value removed, at fixed (k^+, k_T)')
    for pr, t in (('g', '-'), ('g', '+'), ('PP', '+')):
        tau = TAU[t]
        lim = closed_limit(pr, tau)
        seq = [summed(pr, tau, e, 0.).real for e in (-.04, -.02, -.01)]
        ri = (8*seq[2] - 6*seq[1] + seq[0])/3
        print('  proj %s tau %s: eta = 0, eps = -.04, -.02, -.01: %s -> %.5g; closed limit %.5g' % (pr, t, np.round(seq, 4), ri, lim))
        for e in (-.4, -.2):
            z = summed(pr, tau, e, 0.)
            d = [abs(summed(pr, tau, e, eta) - z) for eta in (1e-4, 1e-6, 1e-8)]
            v = [abs(feyn(pr, tau, e, eta) - feyn(pr, tau, e)) for eta in (1e-6, 1e-8)]
            print('    eps = %.1f: virtual cut alone: power of eta %.3f' % (e, np.log10(v[0]/v[1])/2))
            print('    eps = %.1f: |S(eta) - S(0)| at eta = 1e-4, 1e-6, 1e-8: %s, power of eta %.3f' % (e, np.array(d), np.log10(d[1]/d[2])/2))
        k0, K0 = point(0.)
        y = G.Y
        ex = lambda v: v[:, None]
        n0 = num(pr, ex(K0), ex(tau), ex(P), (1 - y)*ex(K0), ex(k0) - y*ex(K0))
        pred = (n0/((1 - y)*-dot(k0, k0) + y*Q2)*np.log(y*(1 - y))*G.YW).sum()*phi(0.)
        z = [summed(pr, tau, 0, eta) for eta in (1e-5, 1e-7, 1e-9)]
        print('    eps = 0 first: S(eta) at 1e-5, 1e-7, 1e-9: %s ; minus Lean-order limit: %.5g ; predicted -int n0/G0 ln(y(1-y)) = %.5g'
              % (np.round(z, 4), z[2].real - lim, -pred))
    print('(d) pole of the vertex graph if the real cut is replaced by its default value 0, divided by f(x), g projection, generic target')
    for Q in (4., 16., 64., 256.):
        q2, q_m, X = Q*Q, Q*Q/.6, .3
        tt, tw = G.nodes([0, .02, .2, .7, 1.5, 3, 6, 12, 20])
        km, kw = G.nodes([-50, -20, -8, -2, -.3, 0])
        tot = 0.
        for ti, wi in zip(tt, tw):
            for kk, ww in ((km, kw), G.nodes(ti/(2*X)*np.array([0, .3, .8, 1]))):
                xv = X + ti/(2*(kk + q_m))
                o = np.ones_like(kk)
                ok = (kk + q_m > 0) & (ti - 2*xv*kk > 0) & (xv < 1)
                kv, Kv = vec(xv, kk, np.sqrt(ti)*o, 0*o), vec(xv - X, kk + q_m, np.sqrt(ti)*o, 0*o)
                j = G.J0('g', kv, Kv, np.outer(TAU['-'], o), np.outer(P, o), np.maximum(ti - 2*xv*kk, 1e-12), q2)
                tot += np.pi*wi*(np.where(ok, G.phi_generic(xv, kk, ti)*j/(2*(kk + q_m)), 0)*ww).sum()
        print('    Q = %3.0f: 1/eps coefficient %.4f' % (Q, .25*tot/float(G.feps(G.phi_generic, np.array(X), 0.))))
