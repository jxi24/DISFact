"""#342: cat's-ears graph with a vertex correction (`catEarsVertexLeftFG`, no region), UV value subtracted, eps -> 0 (paper model).

Model T = psi(k) psi(p) psi(k') psi(p') tau x tau, p = k + q, psi = |k^+|^(e-1) (1-|k^+|)^2 exp(-|k^2| - k_T^2) (m = P^+ = 1), tau = (1,1,0):
nonzero at k^- = 0 and p^- = 0; e is H3's small-k^+ exponent (`eta` in `decay`). T factorizes, so L = I1.I2 (Lorentz product):
I2^mu = int psi psi 4 tau^mu (tree side), I1^mu = int psi psi tr[tau Lambda^mu] with the finite part of the vertex, both legs off shell:
  virtual cut  4 tau (-2 - 2 int ln M^2) - int N0/M^2, M^2 - i0;  real cuts 2 pi x two-body average of N/(k-l)^2 (p^2 > 0) and mirror.
Phases between cuts are not fixed by H3 (T at different cuts is independent), so each cut is bounded separately.
(k^+, k^-) are replaced by al = k^+k^-, be = p^+p^-; both roots kept (root B: k^+ ~ x, k^- = al/k^+ passes through 0).
"""
import numpy as np

X = .3
gl = np.polynomial.legendre.leggauss


def nodes(e, n):
    x, w = gl(n)
    e = np.asarray(e, float)
    h = (e[1:] - e[:-1])/2
    return (h[:, None]*x + (e[1:] + e[:-1])[:, None]/2).ravel(), (h[:, None]*w).ravel()


V, VW = nodes(np.concatenate([[0], np.geomspace(1e-6, .5, 8), 1 - np.geomspace(1e-6, .5, 8)[::-1][1:], [1]]), 5)


def dot(a, b):
    return a[0]*b[1] + a[1]*b[0] - a[2]*b[2]


def N(tau, w, a, b, ab):
    """tr[tau (-2 b gamma^mu a)] w_mu; bilinear, no eps part needed."""
    return -8*(dot(tau, b)*dot(a, w) - dot(tau, w)*ab + dot(tau, a)*dot(b, w))


def virt(tau, w, k, p, k2, p2, Q2):
    out = 0.
    lg = 0.
    kp = (k2 + p2 + Q2)/2
    for v, vw in zip(V, VW):
        A = -(v*p2 + (1 - v)*k2) + 0j
        A = np.where(A.real < 0, A.real - 1e-300j, A.real)
        B = v*(1 - v)*Q2
        A = np.where(abs(A/B - 1) < 1e-3, B*(1 + 1e-3), A)
        d = B - A
        lnA = np.log(abs(A)) - 1j*np.pi*(A.real < 0)
        M0 = (np.log(B) - lnA)/d
        M1 = (1 - A*M0)/d
        M2 = (.5 - A*M1)/d
        S = v*p + (1 - v)*k
        Sp, Sk, SS = v*p2 + (1 - v)*kp, v*kp + (1 - v)*k2, v*v*p2 + (1 - v)**2*k2 + 2*v*(1 - v)*kp
        n0 = N(tau, w, p, k, kp)
        n2 = N(tau, w, S, S, SS)
        n1 = -N(tau, w, S, k, Sk) - N(tau, w, p, S, Sp)
        out = out - vw*(n0*M0 + n1*M1 + n2*M2)            # measure e de dv, M^2 = e[...]
        lg = lg + vw*(-.25 + .5*np.log(B) - .5*d*M2)
    return out + 4*dot(tau, w)*(-2 - 2*lg)


def real(tau, w, k, p, k2, p2, Q2):
    """2 pi <N/(k-l)^2> for the cut (l, p-l), p^2 > 0, p^+ > 0."""
    s = np.maximum(p2, 1e-300)
    kp = (k2 + s + Q2)/2
    B, A = np.sqrt(kp**2 - s*k2), k2 - kp
    I0 = (np.log(abs(k2)*Q2/(B - A)**2) + 1j*np.pi*(k2 > 0))/(2*B)         # (A+B)(A-B) = -k^2 Q^2
    I1 = (1 - A*I0)/B
    I2 = -A*I1/B
    dr = (s*k - kp*p)/B
    # quadratic in c: l = p/2 + c dr/2 + perp, <perp perp> = -(1-c^2) s/8 (g - g_par)
    lk, lp = lambda c: kp/2 + c*(s*k2 - kp*kp)/B/2, lambda c: s/2

    def nn(c):
        l = p/2 + c*dr/2
        return N(tau, w, p - l, k - l, kp - lk(c) - lp(c))
    kk = 1/(k2*s - kp**2)
    gpar = kk*(s*dot(tau, k)*dot(w, k) + k2*dot(tau, p)*dot(w, p) - kp*(dot(tau, k)*dot(w, p) + dot(tau, p)*dot(w, k)))
    pp = -16*(-s/8)*(dot(tau, w) - gpar)                  # from tau.l l.w twice (l.l = 0 is already used)
    n0, a, b = nn(0) + pp, nn(1), nn(-1)
    J = n0*I0 + (a - b)/2*I1 + ((a + b)/2 - n0)*I2
    return 2*np.pi*np.where((p2 > 0) & (p[0] > 0), J, 0)


def run(Q, es, n):
    """rows: tree x tree, virtual, real p-cut, real k-cut; one column per exponent e."""
    Q2, qm = Q*Q, Q*Q/(2*X)
    t, tw = nodes([0, .3, 1.5, 5], n)
    tot = np.zeros((4, 2, len(es)), complex)
    c = np.array([1e-7, 1e-4, .02, .3])
    for ti, wi in zip(t, tw):
        h = ti/2
        ed = np.unique(np.concatenate([[-9, -4, -1.5], -c[::-1], [0], h*np.array([1e-6, 1e-3, .1, .5, .9, .999, 1, 1.001, 1.1, 1.5]),
                                       h + np.array([1, 3, 8])]))
        a, aw = nodes(ed[np.concatenate([[True], np.diff(ed) > 1e-12])], n)
        al, be = (m.ravel() for m in np.meshgrid(a, a, indexing='ij'))
        ww = np.outer(aw, aw).ravel()*wi*np.pi*np.exp(-abs(2*al - ti) - abs(2*be - ti) - 2*ti)
        keep = ww > 1e-9*ww.max()
        al, be, ww = al[keep], be[keep], ww[keep]
        for root in 'AB':
            if root == 'A':                              # k^+ small, p^+ ~ -x
                b = al - be - Q2/2
                d = np.sqrt(b*b + 4*qm*X*al)
                kp, km = 2*X*al/(b - d), (b - d)/(2*X)
                pp, pm = kp - X, km + qm
                pp = np.where(abs(pm) > 1e-3*qm, pp, be/np.where(pm == 0, 1, pm))
                pm = be/pp
            else:                                        # p^+ small, k^+ ~ x
                b = be - al - Q2/2
                d = np.sqrt(b*b + 4*qm*X*be)
                pp = -2*X*be/(b - d)
                pm, kp = be/pp, pp + X
                km = al/kp
            u = np.abs(kp*pp)
            base = ww/abs(km*pp - kp*pm)*(np.clip(1 - abs(kp), 0, None)*np.clip(1 - abs(pp), 0, None))**2
            wt = np.array([base*u**(e - 1) for e in es])
            k2, p2 = 2*al - ti, 2*be - ti
            o = np.ones_like(kp)
            k, p, tau = np.array([kp, km, np.sqrt(ti)*o]), np.array([pp, pm, np.sqrt(ti)*o]), np.array([o, o, 0*o])
            for j, w in enumerate((np.array([0*o, o, 0*o]), np.array([o, 0*o, 0*o]))):          # picks mu = +, -
                for i, f in enumerate((4*dot(tau, w), virt(tau, w, k, p, k2, p2, Q2), real(tau, w, k, p, k2, p2, Q2),
                                       real(tau, w, p, k, p2, k2, Q2))):
                    tot[i, j] += wt@f
    return np.array([tot[i, 0]*tot[0, 1] + tot[i, 1]*tot[0, 0] for i in range(4)])


if __name__ == '__main__':
    ES, QS = (1., .75, .5), (8, 16, 32, 64, 128, 256)
    tab = np.array([run(float(Q), ES, 4) for Q in QS])
    chk = {Q: run(float(Q), ES, 5) for Q in (8, 128)}
    print('columns: tree x tree (= 1/eps coefficient left if the UV value is dropped), virtual, real p-cut, real k-cut (UV value removed)')
    for j, e in enumerate(ES):
        print('e = %.2f' % e)
        for i, Q in enumerate(QS):
            a = abs(tab[i, :, j])
            print('  Q=%3d  ' % Q + '  '.join('%.4e' % v for v in a)
                  + ('  powers of 1/Q ' + ' '.join('%.2f' % v for v in np.log2(abs(tab[i - 1, :, j])/a)) if i else '')
                  + ('  rel. quad err ' + ' '.join('%.0e' % v for v in abs(chk[Q][:, j] - tab[i, :, j])/a) if Q in chk else ''))
