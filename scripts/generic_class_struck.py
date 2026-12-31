"""#387 A.1: struck-quark-line graph: cut through the self-energy loop, cuts beside it (scaleless, value 0), UV value; minus the same for T_{T}.

At fixed (k^-, k_T), s = K^2, B(xi) = trace weight, s1 = s at xi = 1 (NOTES/study-witness-dimreg.md section 5, there for T = 1):
  E = 1/(2 K^-) { int_0^s1 ds [B phi(xi(s)) - B phi(xi(0))]/s + B phi(xi(0)) (ln(s1/mu^2) - 1) };
  region {T}: k -> (xi,0,0), P -> P^, K^- -> q^-, tau -> its tau^+ part.  The PP mode of the region is 0.
Printed: remainder/(weight f(x)).  Controls: no region; UV value left out of the exact graph only (then a pole a/eps stays: a printed).
Usage: generic_class_struck.py target x [n]
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generic_class_lib as L                                          # noqa: E402

QS = (4., 16., 64., 256.)


def kgrid(name, x, qm, n):
    """nodes in t and (function of t) k^-; edges at k^- = 0, t/2, t/(2x) and, for gap, at the end of the support."""
    te = [0, 1e-3, .03, .2, .7, 1.5, 3, 6, 12, 28] + (list(np.geomspace(60, 3e6, 13)) if name == 'edge' else [])
    t, tw = L.nodes(te, n)

    def km(ti):
        if name == 'gap':                                              # k^- < -(x + t)/(2(1-x))
            k0, top = -(x + ti)/(2*(1 - x)), None
        else:
            k0, top = 0., ti/(2*x)
        lo = {'edge': 1e7, 'gap': 1e5}.get(name, 60/(2*x))
        dep = np.concatenate([[0], [1e-4, .01, .05, .15, .35, .65, 1], np.geomspace(1, lo, {'edge': 26, 'gap': 20}.get(name, 12))[1:]])
        dep = dep[dep < qm + k0]
        ed = np.concatenate([(k0 - dep)[::-1]])
        if qm + k0 > dep[-1]:
            ed = np.concatenate([[-qm], ed])
        if top is not None:
            ed = np.concatenate([ed, top*np.array([.02, .1, .25, .45, .65, .82, .94, .99, .9999, 1])])
        return L.nodes(ed, n)
    return t, tw, km


def xend(name, km, t):
    """upper end in xi of the support of phi at fixed (k^-, t)"""
    if name == 'gap':
        return np.clip((-2*km - t)/(1 + np.maximum(-2*km, 0)), 0, 1)
    return np.where(km > 0, np.minimum(1, t/(2*np.maximum(km, 1e-300))), 1.)


def run(name, x, Q, n):
    Q2, xn = Q*Q, L.xnacht(x, Q)
    qm, qh = Q2/(2*xn), Q2/(2*x)
    zz, zw = L.nodes(np.concatenate([[0], np.geomspace(1e-9, .1, 14), [.3, .6, .85, .97, 1]]), n)
    t, tw, kmg = kgrid(name, x, qm, n)
    ex, rg, nouv = np.zeros((2, 3)), 0., np.zeros((2, 3))
    fx = 0.

    def B(xi, km, ti, pm):                                             # [mode, comp]
        o = np.ones_like(xi)
        tau = ((o, 0*o, 0*o), (0*o, o, 0*o), (0*o, 0*o, np.sqrt(ti)*o))
        KP = (xi - xn)/2 + pm
        A = [(xi - xn)*c[1] + pm*c[0] - np.sqrt(ti)*c[2] for c in tau]
        return np.array([A, [KP*(c[1] + c[0]/2) - a/2 for c, a in zip(tau, A)]])
    for ti, wi in zip(t, tw):
        km, kw = kmg(ti)
        pw = np.pi*wi*kw
        f = lambda xi, k: L.phi(name, xi, ti - 2*xi*k, ti, x)
        # region, same nodes
        f0 = f(np.full_like(km, x), km)
        dx = np.maximum(xend(name, km, ti) - x, 1e-15)
        S = Q2*dx/x
        xi = x + dx[:, None]*zz
        inner = ((f(xi, km[:, None]) - f0[:, None])/zz*zw).sum(-1)
        rg += .5*(pw*(inner + f0*(np.log(S) - 1))).sum()
        fx += (pw*f0).sum()
        # exact
        pm = km + qm
        ok = pm > 0
        k, p, w = km[ok], pm[ok], pw[ok]
        xv = xn + ti/(2*p)
        xe = xend(name, k, ti)
        ok = xv < xe
        k, p, w, xv, xe = k[ok], p[ok], w[ok], xv[ok], xe[ok]
        if not len(k):
            continue
        s1 = 2*(xe - xv)*p
        b0 = B(xv, k, ti, p)*f(xv, k)
        xi = xv[:, None] + (xe - xv)[:, None]*zz
        bb = B(xi, k[:, None], ti, p[:, None])*f(xi, k[:, None])
        v = ((bb - b0[..., None])/zz*zw).sum(-1) + b0*(np.log(s1) - 1)
        ex += (v*w/(2*p)).sum(-1)
        nouv += (b0*w/(2*p)).sum(-1)
    W = L.weights(x, Q)/(.5*fx)
    return W @ ex - rg/(.5*fx)*np.array([1., 0, 0]), W @ ex, W @ nouv, 2*fx/fx/2


if __name__ == '__main__':
    name, x = sys.argv[1], float(sys.argv[2])
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    print('struck line, target %s, x = %g, n = %d' % (name, x, n))
    old = None
    for Q in [float(v) for v in sys.argv[4].split(',')] if len(sys.argv) > 4 else QS:
        r, e, a, _ = run(name, x, Q, n)
        pw = np.full((2, 3), np.nan) if old is None else np.log(abs(old[1]/r))/np.log(Q/old[0])
        old = (Q, r)
        for i in (0, 1):
            print(' Q=%4.0f F%d  rem lead %+.3e small %+.3e k_T %+.3e  powers %5.2f %5.2f %5.2f | no region %+.3f | no UV value: pole %.3f/eps'
                  ' | tree remainder %+.2e' % (Q, i + 1, *r[i], *pw[i], e[i, 0], a[i, 0], a[i, 0] - 1))
        sys.stdout.flush()
