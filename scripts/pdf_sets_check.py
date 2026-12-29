#!/usr/bin/env python3
"""Check LHAPDF grids against what the one-loop DIS theorem uses or implies for PDFs.

  python3 -I pdf_sets_check.py [--members N] GRID_DIR [GRID_DIR ...]      (numpy; N = 0, default: all members)

GRID_DIR holds <SET>.info and <SET>_NNNN.dat (lhagrid1). Interpolation: cubic Hermite in (ln x, ln Q) on x f, with
averaged finite-difference slopes, the LHAPDF "logcubic" rule; written here, not the LHAPDF library.
Everything here is NUMERICAL. Coefficient: hardLimit [P4.h14.e8] and conv [R.8], copied from the Lean definitions.
Gluon coefficient (outside the theorem): Vermaseren, Vogt, Moch, hep-ph/0504242, App. B, c_{2,g}^(1)(x).
"""
import sys, os, glob, re, time
import numpy as np

CF = 4/3
FL = [-5, -4, -3, -2, -1, 21, 1, 2, 3, 4, 5]
CH = {1: -1/3, 2: 2/3, 3: -1/3, 4: 2/3, 5: -1/3}
XS = np.array([1e-4, 1e-3, .01, .1, .3, .5, .7, .9])
GX, GW = np.polynomial.legendre.leggauss(12)


# ---------- grids ----------
def slopes(t, y):
    d = np.diff(y, axis=0)/np.diff(t).reshape((-1,)+(1,)*(y.ndim-1))
    return np.concatenate([d[:1], (d[1:]+d[:-1])/2, d[-1:]])


def hermite(t, y, s):
    """cubic Hermite interpolation of y (axis 0) at points s inside [t0, tn]"""
    m = slopes(t, y)
    i = np.clip(np.searchsorted(t, s, side='right')-1, 0, len(t)-2)
    h = t[i+1]-t[i]; u = (s-t[i])/h
    sh = (-1,)+(1,)*(y.ndim-1); h, u = h.reshape(sh), u.reshape(sh)
    return ((2*u**3-3*u**2+1)*y[i] + (u**3-2*u**2+u)*h*m[i] + (3*u**2-2*u**3)*y[i+1] + (u**3-u**2)*h*m[i+1])


def read(path):
    """list of (x, Q, xf[x, Q, flavour in order FL])"""
    out = []
    with open(path) as fh:
        blocks = fh.read().split('---')[1:]
    for b in blocks:
        L = b.strip().split('\n', 3)
        if len(L) < 4:
            continue
        x, q, ids = (np.array(l.split(), float) for l in L[:3])
        a = np.array(L[3].split(), float).reshape(len(x), len(q), len(ids))
        ids = [int(i) for i in ids]
        out.append((x, q, a[:, :, [ids.index(f) for f in FL]]))
    return out


def slice_q(sub, Q):
    """x knots and xf[x, flavour] at scale Q (upper subgrid at a threshold)"""
    for x, q, a in reversed(sub):
        if q[0] <= Q*(1+1e-9):
            return x, hermite(np.log(q), a.transpose(1, 0, 2), np.array([np.log(max(Q, q[0]))]))[0]
    x, q, a = sub[0]
    return x, a[:, 0]


class Fn:
    """f(y) = xf(y)/y from knots, 0 above y = 1 (support)"""
    def __init__(s, x, v): s.t, s.v = np.log(x), v
    def __call__(s, y):
        y = np.asarray(y, float); o = np.zeros(y.shape); k = (y <= 1) & (np.log(y) >= s.t[0]-1e-12)
        o[k] = hermite(s.t, s.v, np.minimum(np.log(y[k]), 0.))/y[k]
        return o


# ---------- convolution ----------
def panels(a, b, n):
    e = np.linspace(a, b, n+1); h = np.diff(e)[:, None]/2
    return (e[:-1, None]+h+h*GX).ravel(), (h*GW).ravel()


def nodes(x, cut=1e-9, n=40):
    """z in (x, 1-cut): logarithmic in z below the middle, logarithmic in 1-z above. returns z, 1-z, weight"""
    m = max(.5, (1+x)/2)
    u, w = panels(np.log(x), np.log(m), n)
    v, r = panels(np.log(cut), np.log(1-m), n)
    return np.r_[np.exp(u), 1-np.exp(v)], np.r_[1-np.exp(u), np.exp(v)], np.r_[w*np.exp(u), r*np.exp(v)]


def plus2(z, y, lf):     # quarkLimit(lf).plus, y = 1 - z
    return CF*((4*np.log(y)-3+2*lf*(1+z*z))/y - 2*(1+z)*np.log(y) - 2*(1+z*z)*np.log(z)/y + 6 + 4*z)


def tail(x, lf):         # int_0^x plus2
    u, w = panels(np.log(1e-14), np.log(x), 60); z = np.exp(u)
    return float((w*z*plus2(z, 1-z, lf)).sum())


def conv(i, f, x, lf=0., cut=1e-9, absolute=False):
    """conv(hardLimit i lf, f, x); absolute: int |plus part|, the integrability test at z = 1"""
    z, y, w = nodes(x, cut); p = plus2(z, y, lf)/(2 if i == 1 else 1)
    fx = float(f(np.array([x]))[0]); fz = f(x/z)/z
    if absolute:
        return float((w*np.abs(p*(fz-fx))).sum())
    r = float((w*p*(fz-fx)).sum()) - fx*tail(x, lf)/(2 if i == 1 else 1)
    return r - (float((w*2*CF*z*fz).sum()) if i == 1 else 0.)


def conv_gluon(g, x, split=False):    # split: coefficient of ln Q^2/mu_f^2 only; per quark flavour (q + qbar), weight e_q^2, mu_f = Q
    z, y, w = nodes(x)
    c = (2-4*z*y)*(np.log(y)-np.log(z)) - 2 + 16*z*y
    return float((w*(2-4*z*y if split else c)*g(x/z)/z).sum())


# ---------- tests on one function ----------
def holder(f, x):
    """sup |f(y)-f(x)|/|y-x| (times x / largest |f| within 10% of min(x, 1-x)) for |y-x|/(1-x) from 1e-1 to 1e-3 and from 1e-4 to 1e-7"""
    fx = float(f(np.array([x]))[0]); r = []; d = .1*min(1-x, x); top = np.abs(f(np.linspace(x-d, x+d, 41))).max()
    for a, b in ((-1, -3), (-4, -7)):
        h = np.logspace(a, b, 25)*min(1-x, x); y = np.r_[x+h, x-h]
        r.append(np.max(np.abs(f(y)-fx)/np.r_[h, h])*x/max(top, 1e-300))
    return r


def loo(x, v):
    """largest error when a knot (1e-5 < x < 0.9) is predicted from two neighbours on each side, over the local size"""
    t = np.log(x); k = [i for i in range(2, len(x)-2) if 1e-5 < x[i] < .9]; e = 0
    for i in k:
        j = [i-2, i-1, i+1, i+2]; p = 0
        for a in j:
            p += v[a]*np.prod([(t[i]-t[b])/(t[a]-t[b]) for b in j if b != a])
        e = max(e, abs(p-v[i])/max(np.abs(v[i-2:i+3]).max(), 1e-3))
    return e


def slope(x, v, a, b, right):
    """d ln|v| / d ln(1-x) (right) or d ln|v| / d ln x, least squares on the knots in [a, b]; nan at sign changes"""
    k = (x >= a) & (x <= b)
    if k.sum() < 3 or np.min(v[k])*np.max(v[k]) <= 0:
        return np.nan
    return np.polyfit(np.log(1-x[k]) if right else np.log(x[k]), np.log(np.abs(v[k])), 1)[0]


g6x, GW6 = np.polynomial.legendre.leggauss(6)


def integral(x, v, p):
    """int x^p (xf) dx/x from the lowest knot to 1"""
    t = np.log(x); h = np.diff(t)[:, None]/2
    s = (t[:-1, None]+h+h*g6x).ravel(); w = (h*GW6).ravel()
    return (w*np.exp(p*s))@hermite(t, v, s)


def rng(a, d=2):
    a = np.asarray(a, float); n = np.isnan(a).sum(); a = a[~np.isnan(a)]
    if not len(a):
        return 'n/a'
    return f'{a[0]:.{d}f} [{a.min():.{d}f}, {a.max():.{d}f}]' + (f' ({n} n/a)' if n else '')


def alphas(info, Q):
    g = lambda k: np.array(re.search(k+r':\s*\[(.*?)\]', info, re.S).group(1).split(','), float)
    q, a = g('AlphaS_Qs'), g('AlphaS_Vals'); q, i = np.unique(q, return_index=True)
    return float(np.interp(np.log(Q), np.log(q), a[i]))


# ---------- report ----------
ROWS = ['max |xf(1)|', 'max |f| on [.9,1]', 'max lam, light quarks', 'Hoelder quotient, fine', 'knot error, all members',
        'all conv finite', 'change of int|..|, cut 1e-6 -> 1e-9', '|gluon share of NLO F2|', '|P_qg g / P_qq q| at x = 1e-3, Q = 100',
        'max |number sum - (2,1,0)|', 'max |momentum - 1|', 'gluon momentum, central']


def report(d, nmem):
    name = os.path.basename(d.rstrip('/')); info = open(glob.glob(d+'/*.info')[0]).read()
    files = sorted(glob.glob(d+'/*_[0-9][0-9][0-9][0-9].dat')); files = files[:nmem] if nmem else files
    val = lambda k: float(re.search(k+r':\s*(\S+)', info).group(1))
    q0, mc, mb = val('QMin'), val('MCharm'), val('MBottom')
    mem = [read(p) for p in files]
    x0 = mem[0][0][0]
    print(f'\n=== {name}: {len(mem)} members, x {x0[0]:.1e}..{x0[-1]:g} ({len(x0)} knots), Q0 = {q0:g}, mc {mc:g}, mb {mb:g}')
    ix = {f: i for i, f in enumerate(FL)}
    combos = {'uv': lambda a: a[:, ix[2]]-a[:, ix[-2]], 'dv': lambda a: a[:, ix[1]]-a[:, ix[-1]],
              'ubar': lambda a: a[:, ix[-2]], 'dbar': lambda a: a[:, ix[-1]], 's': lambda a: a[:, ix[3]],
              'g': lambda a: a[:, ix[21]]}
    qtot = [i for i, f in enumerate(FL) if f != 21]
    W = {k: 0. for k in ROWS}; W['set'] = name; W['all conv finite'] = True
    for Q in (q0, 2., 10., 100.):
        S = [slice_q(m, Q) for m in mem]; x = S[0][0]; A = np.array([s[1] for s in S])
        print(f'--- Q = {Q:g} GeV')
        print(f'  max |xf(1)|, all flavours, members: {np.abs(A[:, -1]).max():.1e};  max |f| on [0.9, 1]: '
              f'{np.abs(A[:, x >= .9]).max()/.9:.1e}')
        for k in ('uv', 'dv', 'ubar', 'g'):
            v = [combos[k](a) for a in A]
            print(f'  (1-x)^b, {k:4s}: b on [.6,.8] {rng([slope(x, u, .6, .8, 1) for u in v])};  on [.9,.99] '
                  f'{rng([slope(x, u, .899, .993, 1) for u in v])}')
        lam = np.array([[-slope(x, a[:, i], 1e-5, 1e-3, 0) for i in qtot if abs(FL[i]) < 4] for a in A])
        print(f'  f ~ x^(-1-lam) on [1e-5,1e-3], light quarks: lam {np.nanmin(lam):.2f}..{np.nanmax(lam):.2f}, central '
              f'{np.nanmin(lam[0]):.2f}..{np.nanmax(lam[0]):.2f};  gluon {rng([-slope(x, a[:, ix[21]], 1e-5, 1e-3, 0) for a in A])}')
        act = [f for f in CH if (f < 4 or (f == 4 and (Q >= mc*(1-1e-9) or np.abs(A[0][:, ix[4]]).max() > 1e-6)) or (f == 5 and Q >= mb))]
        F = [Fn(x, sum(CH[f]**2*(a[:, ix[f]]+a[:, ix[-f]]) for f in act)) for a in A]
        sing = [[Fn(x, a[:, i]) for i in qtot if abs(FL[i]) < 4] for a in A[:1]]
        h = np.array([holder(f, xx) for f in F for xx in XS[1:]]); hs = np.array([holder(f, xx) for f in sing[0] for xx in XS[1:7]])
        print(f'  Hoelder quotient x|df|/(|f||dy|), sum e2(q+qb), x .001...9: coarse {h[:, 0].max():.1f}, fine {h[:, 1].max():.1f}'
              f' (alpha = 1);  single light flavours to .7: {hs[:, 0].max():.1f}, {hs[:, 1].max():.1f}')
        print(f'  knot prediction error (jump/kink search), 1e-5<x<.9: light quarks {max(loo(x, a[:, i]) for a in A for i in qtot if abs(FL[i]) < 4):.1e}'
              f', central {max(loo(x, A[0][:, i]) for i in qtot if abs(FL[i]) < 4):.1e}')
        c = {}; inc = 0
        for i in (1, 2):
            c[i] = np.array([[conv(i, f, xx) for xx in XS] for f in F])
            f0 = np.array([[float(f(np.array([xx]))[0]) for xx in XS] for f in F])
            for f in F[:1]:
                for xx in XS:
                    a = [conv(i, f, xx, cut=t, absolute=True) for t in (1e-6, 1e-9)]; inc = max(inc, abs(a[1]/a[0]-1))
        al = alphas(info, Q)/(4*np.pi)
        ok = np.isfinite(c[1]).all() and np.isfinite(c[2]).all()
        print(f'  conv(hardLimit) F1, F2, x 1e-4...9, all members finite: {ok}; int|..| change, cut 1e-6 -> 1e-9: {inc:.1e}')
        r = lambda i: ' '.join(f'{v:.2f}' for v in al*c[i][0]/(f0[0]*(1 if i == 2 else .5)))
        print(f'    a_s C x f / Born at x = {" ".join(f"{v:g}" for v in XS)}:  F2 {r(2)};  F1 {r(1)}')
        e2 = sum(CH[f]**2 for f in act); gl = Fn(x, A[0][:, ix[21]])
        G = al*e2*np.array([conv_gluon(gl, xx) for xx in XS]); T = f0[0]+al*c[2][0]+G
        print(f'    omitted gluon term, share of NLO F2 (mu = Q, {len(act)} massless flavours): {" ".join(f"{v:+.2f}" for v in G/T)}')
        dq = np.array([conv(2, F[0], xx, 1.)-conv(2, F[0], xx, 0.) for xx in XS]); dg = e2*np.array([conv_gluon(gl, xx, True) for xx in XS])
        print(f'    omitted P_qg x g / P_qq x q in d/dlnQ2 of sum e2(q+qb): {" ".join(f"{v:+.1f}" for v in dg/dq)}')
        N = lambda f: [integral(x, a[:, ix[f]]-a[:, ix[-f]], -0.) for a in A]
        M = np.array([integral(x, a, 1.) for a in A])
        print(f'  numbers u {rng(N(2), 3)}, d {rng(N(1), 3)}, s {rng(N(3), 3)};  momentum {rng(M.sum(1), 4)}, gluon part {rng(M[:, ix[21]], 3)}'
              f', s+sb {M[0, ix[3]]+M[0, ix[-3]]:.3f}, c+cb {M[0, ix[4]]+M[0, ix[-4]]:.4f}, b+bb {M[0, ix[5]]+M[0, ix[-5]]:.4f}')
        for key, v in (('max |xf(1)|', np.abs(A[:, -1]).max()), ('max |f| on [.9,1]', np.abs(A[:, x >= .9]).max()/.9),
                       ('max lam, light quarks', np.nanmax(lam)), ('Hoelder quotient, fine', h[:, 1].max()),
                       ('knot error, all members', max(loo(x, a[:, i]) for a in A for i in qtot if abs(FL[i]) < 4)),
                       ('change of int|..|, cut 1e-6 -> 1e-9', inc), ('|gluon share of NLO F2|', np.abs(G/T).max()),
                       ('|P_qg g / P_qq q| at x = 1e-3, Q = 100', abs(dg/dq)[1] if Q == 100. else 0.), ('max |number sum - (2,1,0)|', max(np.abs(np.array(N(2))-2).max(), np.abs(np.array(N(1))-1).max(), np.abs(N(3)).max())),
                       ('max |momentum - 1|', np.abs(M.sum(1)-1).max()), ('gluon momentum, central', M[0, ix[21]])):
            W[key] = max(W[key], v)
        W['all conv finite'] &= bool(ok)
        k = (x >= 1e-5) & (x <= .9); neg = {}
        for i, f in enumerate(FL):
            if abs(f) > 3 and f != 21:
                continue
            B = A[:, k, i]; j = np.unravel_index(B.argmin(), B.shape)
            if B[j] < -1e-6:
                neg[f] = f'{(B.min(1) < -1e-6).sum()} members ({(B.min(1) < -1e-3).sum()} below -1e-3), min xf {B[j]:.1e} at x = {x[k][j[1]]:.2g}'
        print(f'  negative (xf < -1e-6) on 1e-5<x<.9: {neg or "none"}')
    return W


def controls():
    print('=== controls (exact functions, not grids)')
    base = lambda y: np.where(y < 1, y**-.5*np.clip(1-y, 0, None)**3, 0.)
    x0 = .3
    tests = {'smooth x^-.5 (1-x)^3 (must pass)': base,
             'jump of 10% just above x = .3 (must fail)': lambda y: base(y)*np.where(y > x0, 1.1, 1.),
             '(1-x)^-.5 (must fail: unbounded)': lambda y: np.where(y < 1, y**-.5*np.clip(1-y, 1e-300, None)**-.5, 0.),
             'exp(-1/(1-x)) (mass gap + decay)': lambda y: np.where(y < 1, y**-.5*np.exp(-1/np.clip(1-y, 1e-300, None)), 0.)}
    t = np.unique(np.r_[np.logspace(-6, -1, 60), np.linspace(.1, .98, 60)])
    for n, f in tests.items():
        h = holder(f, x0); a = [conv(2, f, x0, cut=c, absolute=True) for c in (1e-6, 1e-9)]
        print(f'  {n}: Hoelder quotient coarse {h[0]:.1f}, fine {h[1]:.1e}; int|..| change {a[1]/a[0]-1:.1e}; knot error {loo(t, t*f(t)):.1e}; '
              f'sup near 1: {np.abs(f(1-np.logspace(-2, -10, 30))).max():.1e}; b on [.6,.8] {slope(t, f(t), .6, .8, 1):.2f}, [.8,.95] {slope(t, f(t), .8, .95, 1):.2f}')
    # against the exact first moments: int_0^1 z^(N-1) C2 = 0 at N = 1 (Adler)
    from numpy.polynomial.legendre import leggauss
    gx, gw = leggauss(200); xx = (gx+1)/2*1.; f = lambda y: np.where(y < 1, 30*y*np.clip(1-y, 0, None)**4, 0.)
    for i, want in ((2, 0.), (1, -CF)):
        s = sum(w/2*conv(i, f, a) for a, w in zip(xx, gw))
        print(f'  first moment of conv, F{i}: {s:+.5f} (exact {want:+.5f})')


if __name__ == '__main__':
    a = sys.argv[1:]; n = 0; t0 = time.time()
    if a[:1] == ['--members']:
        n = int(a[1]); a = a[2:]
    controls()
    R = [report(d, n) for d in a]
    print('\n=== worst case over members, Q and x')
    print(' '*41+''.join(f'{r["set"].split("_")[0][:13]:>14s}' for r in R))
    for k in ROWS:
        print(f'{k:41s}'+''.join(f'{str(r[k]) if isinstance(r[k], bool) else format(r[k], ".2g"):>14s}' for r in R))
    print(f'\n{time.time()-t0:.0f} s')
