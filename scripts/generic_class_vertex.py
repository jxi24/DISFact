"""#387 A.2: vertex graph `vertexLeft` (all cuts - region terms - UV value, eps -> 0) for the worst-case targets of generic_class_lib.

Formulas and conventions: generic_targets_lib.py (#342).  New here: grids for power tails and the edge xi = 1, exact F1, F2 weights with x_N in the
exact graph, massless P in the region terms.  Controls: without R2, without R1 (+ its UV value).
Usage: generic_class_vertex.py target x [n] [Q,Q,...]
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_class_lib as L                                          # noqa: E402
import generic_targets_lib as G                                        # noqa: E402
from generic_class_struck import kgrid, xend                                 # noqa: E402


def exact(pr, name, x, Q, n):
    """[comp] sum over cuts minus UV value; projections 'g' and 'PP' normalized as in generic_targets_lib, x_N in all momenta."""
    xn = L.xnacht(x, Q)
    Q2, qm = Q*Q, Q*Q/(2*xn)
    zz, zw = L.nodes(np.concatenate([[0], np.geomspace(1e-9, .03, 10), [.08, .18, .35, .6, .85, .97, 1]]), n)
    t, tw, kmg = kgrid(name, x, qm, n + 2)
    tot = np.zeros(3)
    for ti, wi in zip(t, tw):
        km, kw = kmg(ti)
        pm = km + qm
        xv = xn + ti/(2*np.maximum(pm, 1e-300))
        xe = xend(name, km, ti)
        ok = (pm > 0) & (xv < xe)
        km, kw, pm, xv, xe = (a[ok] for a in (km, kw, pm, xv, xe))
        kt = np.sqrt(ti)
        f = lambda xi, k: L.phi(name, xi, ti - 2*xi*k, ti, x)
        # skip points where the target is negligible for every xi
        keep = np.max([f(xv + (xe - xv)*v, km) for v in (0, .01, .05, .2, .4, .6, .8, .9, .95, .99, .999)], axis=0)*kw*wi > 1e-15
        km, kw, pm, xv, xe = (a[keep] for a in (km, kw, pm, xv, xe))
        if not len(km):
            continue
        s1 = 2*(xe - xv)*pm

        def mom(xi, k_m):
            o = np.ones_like(xi)
            k = G.vec(xi, k_m, kt*o, 0*o)
            K = G.vec(xi - xn, k_m + qm, kt*o, 0*o)
            taus = [G.vec(o, 0*o, 0*o, 0*o), G.vec(0*o, o, 0*o, 0*o), G.vec(0*o, 0*o, kt*o, 0*o)]
            return k, K, taus, G.vec(o, .5*o, 0*o, 0*o)
        k, K, taus, P = mom(xv, km)
        rv = ti - 2*xv*km
        fv, on = f(xv, km), rv > 1e-13
        rs = np.where(on, rv, 1.)
        s = s1[:, None]*zz
        xi = xv[:, None] + (xe - xv)[:, None]*zz
        kk = np.broadcast_to(km[:, None], xi.shape)
        fx = f(xi, kk)
        m = fx > 0
        k2, K2, taus2, P2 = mom(xi[m], kk[m])
        r2 = np.maximum(ti - 2*xi[m]*kk[m], 1e-14)
        for j in range(3):
            v = np.where(on, fv*G.virt_plus_pole(pr, k, K, taus[j], P, rs, Q2, s1), 0.)
            n0 = np.where(on, G.J0(pr, k, K, taus[j], P, rs, Q2)*fv, 0.)
            J = np.zeros_like(xi)
            J[m] = G.J4(pr, k2, K2, taus2[j], P2, s[m], r2, Q2)*fx[m]
            v = v - ((J - n0[:, None])/zz*zw).sum(-1)
            tot[j] += np.pi*wi*(v/(2*pm)*kw).sum()
    return tot*G.norm(pr, xn, Q)


CACHE = {}


def make_feps(name, x0, n=8):
    def feps(_, xi, eps):
        xi = np.asarray(xi, float)
        key = (name, xi.shape, tuple(np.round(xi.ravel()[:4], 13)), round(float(xi.ravel()[-1]), 13))
        if key not in CACHE:
            CACHE[key] = [tuple(a.ravel()[np.abs(w.ravel()) > 1e-22] for a in (np.log(U*np.ones_like(w)), w))
                          for U, w in (L.density(name, v, x0, n, ut=True) for v in xi.ravel())]
        return np.array([(w*np.exp(-eps*lu)).sum() for lu, w in CACHE[key]]).reshape(xi.shape)
    return feps


def run(name, x, Q, n):
    G.feps = make_feps(name, x)
    f0 = float(L.density(name, x, x))
    ex, rg = {}, {}
    for pr in ('g', 'PP'):
        ex[pr] = exact(pr, name, x, Q, n)/f0
        rg[pr] = G.laurent(lambda e: G.regions(pr, None, x, Q, e, 0.), rad=.1 if 'cusp' in name else .2, n=24)/f0
    xn, W = L.xnacht(x, Q), L.weights(x, Q)
    E = W[:, :1]*ex['g'] + W[:, 1:]*ex['PP']*Q*Q/(16*xn*xn)
    R = rg['g'][None] + np.array([1., 3.])[:, None, None]*rg['PP'][None]/4     # [F, Laurent, term]
    T1, T2 = R[:, 2, 0] - R[:, 2, 1], R[:, 2, 2]
    rem = E.copy()
    rem[:, 0] -= T1 + T2
    return rem, E[:, 0], E[:, 0] - T1, E[:, 0] - T2, np.abs(R[:, :2, 0] - R[:, :2, 1] + R[:, :2, 2]).max()


if __name__ == '__main__':
    name, x = sys.argv[1], float(sys.argv[2])
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    print('vertex, target %s, x = %g, n = %d' % (name, x, n))
    old = None
    for Q in [float(v) for v in sys.argv[4].split(',')] if len(sys.argv) > 4 else (4., 16., 64., 256.):
        r, e, c2, c1, pole = run(name, x, Q, n)
        pw = np.full((2, 3), np.nan) if old is None else np.log(abs(old[1]/r))/np.log(Q/old[0])
        old = (Q, r)
        for i in (0, 1):
            print(' Q=%4.0f F%d  rem lead %+.3e small %+.3e k_T %+.3e  powers %5.2f %5.2f %5.2f | E %+.3f no R2 %+.3f no R1 %+.3f | poles %.0e'
                  % (Q, i + 1, *r[i], *pw[i], e[i], c2[i], c1[i], pole))
        sys.stdout.flush()
