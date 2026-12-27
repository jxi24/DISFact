#!/usr/bin/env python3
"""P4.h11.c3 (order of integration) and the ladder region {T,x}: integrals with H3 amplitudes.  numpy.
Run: python3 -I scripts/study_a_exchange.py       (NOTES/study-p4k2-matching.md)
Variables: p = target leg, z = xP+/p+, k = p - l, w = k_T - z p_T, W = w^2 + rho^2, V = -p^2 >= 0, mu = (1-z)(z V - i eta):
  k^2 + i eta = -(W + mu)/(1-z).   Master integral [P0.d38]:  int d^{2-2e} 1/(W + mu) = pi^{1-e} Gamma(e) mu^{-e}.
"""
import cmath, math
import numpy as np
gam = math.gamma
def gl(n, a, b):
    t, w = np.polynomial.legendre.leggauss(n); return (b - a) / 2 * t + (a + b) / 2, (b - a) / 2 * w
def panels(n, pts):
    xs, ws = zip(*(gl(n, a, b) for a, b in zip(pts, pts[1:]))); return np.concatenate(xs), np.concatenate(ws)

# ---- A. exchange of int dk^- with the continued transverse integral, at fixed p+, p_T
z, pT2 = 0.45, 0.3
def amp(V, kind):
    if kind == 'hoelder':                                                       # alpha = 1/3 cusps, decay faster than any power
        return np.exp(-V) * (np.abs(np.sin(3 * V)) ** (1 / 3) + .3 * np.abs(V - 1.1) ** (1 / 3)) * (V > 0)
    if kind == 'power': return (1 + V) ** -1.25 * (V > 0)                         # violates H3 decay: second moment infinite
def vgrid(kind, n):
    if kind == 'power':
        t, w = panels(n, np.linspace(0, 1, 9)); return t ** 8 / (1 - t ** 8), w * 8 * t ** 7 / (1 - t ** 8) ** 2
    pts = [0.0, 1.1] + [j * math.pi / 3 for j in range(1, 36)]; pts = sorted(pts); X, WW = [], []
    for a, b in zip(pts, pts[1:]):                                              # smooth map V = a + (b-a) s^3(10-15s+6s^2): cusps resolved
        s, w = gl(n, 0, 1); X.append(a + (b - a) * s ** 3 * (10 - 15 * s + 6 * s * s)); WW.append(w * (b - a) * 30 * s * s * (1 - s) ** 2)
    return np.concatenate(X), np.concatenate(WW)
def parts(V, eta):
    """(1-z)^2 num/((W+mu)(W+mubar)), num = c0 + c2 W (ladder numerators: k+^2, k_T^2 + rho^2 after the odd part drops)"""
    mu = (1 - z) * (z * V - 1j * eta); return mu, np.conj(mu)
C0, C2 = 0.7, 1.3
def mix(W, V, a, eta):                                                          # f(W) = int dV amp num/(...)
    mu, mb = parts(V, eta); W = np.asarray(W)[..., None]
    return ((C0 + C2 * W) / ((W + mu) * (W + mb)) * a).sum(-1)
def closed(V, eta, e):                                                          # inner continued integral at each p^-
    mu, mb = parts(V, eta); m = lambda u: math.pi ** (1 - e) * gam(e) * u ** (-e)
    return (C0 * (m(mu) - m(mb)) + C2 * (-mu * m(mu) + mb * m(mb))) / (mb - mu)
def continued(V, a, eta, e, n, terms):
    """int d^{2-2e} f(W) for e < 0 by [P0.d38]: the measure is pi^{1-e}/Gamma(1-e) W^{-e} dW; tail expansion subtracted."""
    mu, mb = parts(V, eta); pref = math.pi ** (1 - e) / gam(1 - e); R = 1.0
    x, w = panels(n, np.linspace(0, 1, 7)); q = 6
    lo = (w * q * x ** (q - 1) * x ** (-q * e) * mix(x ** q, V, a, eta)).sum()   # 0 < W < 1
    S = lambda j: ((mu ** (j + 1) - mb ** (j + 1)) / (mu - mb) * a).sum() if j >= 0 else 0   # 1/((W+mu)(W+mb)) = sum (-1)^j s_j W^{-2-j}
    co = [C2 * (-1) ** j * S(j) + (C0 * (-1) ** (j - 1) * S(j - 1) if j else 0) for j in range(terms)]   # W^{-1-j}
    u = x ** q; W = 1 / u
    f = mix(W, V, a, eta) - sum(c * u ** (1 + j) for j, c in enumerate(co))
    hi = (w * q * x ** (q - 1) * u ** (e - 2) * f)[u > 1e-9].sum()
    tail = sum(-c / (-e - j) for j, c in enumerate(co))                         # -int_0^1 continued: int_1^oo W^{-e-1-j}
    return pref * (lo + hi + tail)

def partA():
    print('A. int d^{2-2e}(int dk^- amp G) against int dk^- amp (int d^{2-2e} G); non-smooth amplitude (Hoelder 1/3)')
    for eta in (.2, .01):
        for e in (-.05, -.2, -.35):
            r = []
            for n in (12, 24):
                V, w = vgrid('hoelder', n); a = amp(V, 'hoelder') * w
                L = continued(V, a, eta, e, 2 * n, 1); R = (a * closed(V, eta, e)).sum(); r.append((L, R))
            L, R = r[1]; V, w = vgrid('hoelder', 24); a = amp(V, 'hoelder') * w
            wrong = L - math.pi ** (1 - e) / gam(1 - e) * C2 * a.sum() / e       # without the continued tail of C2/W
            print('  eta %.2f  e %.2f  outside-in %.8f  inside-out %.8f  rel. diff %.1e (coarser grid %.1e); control, tail term dropped: %.1e'
                  % (eta, e, L.real, R.real, abs(L - R) / abs(R), abs(r[0][0] - r[0][1]) / abs(R), abs(wrong - R) / abs(R)))
    print('  subtraction moments int dV V^j amp, j = 0..3; H3 amplitude and the excluded power-law amplitude, two cutoffs:')
    for kind in ('hoelder', 'power'):
        for n in (12, 24):
            V, w = vgrid(kind, n); a = amp(V, kind) * w; print('   %-8s n=%d ' % (kind, n), ' '.join('%.4g' % (a * V ** j).sum() for j in range(4)))

# ---- B. ladder {T,x}:  T1 = T_{T,x} Gamma, T2 = T_{T,x}T_{T,x,y} Gamma, gamma^- and p_T-slash parts of the target matrix
X = 0.3
def mellin(eta, e, amp1, amp2, n):
    """common factors dropped.  T1 = (1/(-i eta)) int l^-/l^{+2} k+^2 amp1/(k^2+i eta);  T2 = T1 + U, U from l_T-slash gamma^- gamma^+."""
    s, ws = gl(n, 0, 1); q = 12; om = s ** q; wo = ws * q * s ** (q - 1)         # om = 1 - z in (0, 1-x)
    om, wo = om * (1 - X), wo * (1 - X); zz = 1 - om; pp = X / zz; lp = X * om / zz
    V, wV = panels(n, [0, .5, 1, 2, 4, 8, 16, 40]); V = V[:, None]; T, wT = panels(n, [0, 1, 3, 8, 20, 40]); T = T[:, None, None]
    mu = om * (zz * V - 1j * eta); J = math.pi ** (1 - e) * gam(e) * mu ** (-e)
    jac = X / zz ** 2 * wo * wV[:, None] / (2 * pp) * wT[:, None, None] * math.pi   # dp+ dp- d^2p_T
    I1 = -om * J * (om ** 2 * T - mu) / (2 * lp)                                 # int l^-/(k^2+i eta), l_T = (1-z)p_T - w
    I2 = -om * J * om * T                                                       # int (l_T . p_T)/(k^2+i eta)
    base = X ** 2 / lp ** 2 / (-1j * eta) * jac
    return (base * I1 * amp1(pp, V, T)).sum(), (base * I2 * amp2(pp, V, T)).sum()
def cut(pp): return np.where(pp < 1, (np.clip(1 - pp, 0, 1)) ** 2, 0)
gen = lambda pp, V, T: cut(pp) * V * np.exp(-V - T)                           # factor V: continuous at p^2 = 0 (clause spacelike)
def special(pp, V, T):
    """gen x (1 + b T) with b chosen so that int dT amp ((1-z)T - z V) = 0 at each (p+, V): the 1/eta coefficient of T1 vanishes"""
    zz = X / pp; o = 1 - zz                                                     # moments of e^{-T}: 1, 1, 2
    b = -(o - zz * V) / (2 * o - zz * V); d = 2 * o - zz * V                     # amp x d stays smooth: use d + (..)T
    return cut(pp) * V * np.exp(-V - T) * (d - (o - zz * V) * T)
def partB():
    e = -.3
    print('B. ladder {T,x} at e = -0.3, units: common factors dropped.  T1 = T_{T,x}, T2 = T1 + U = T_{T,x}T_{T,x,y}')
    for name, a1 in (('generic amp', gen), ('special amp (smooth, H3)', special)):
        for eta in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
            v = [mellin(eta, e, a1, gen, n) for n in (24, 36)]
            print('  %-25s eta %.0e  T1 %12.5g%+12.5gi   U %12.5g%+12.5gi   (grid change %.0e)' % (name, eta, v[1][0].real, v[1][0].imag,
                  v[1][1].real, v[1][1].imag, max(abs(v[0][i] - v[1][i]) / abs(v[1][i]) for i in (0, 1))))

# ---- C. two target K gluons near l1+ = l2+ = 0 (H3 clause holder_gluon treats one zero-plus gluon at a time)
def wil(eta, phi, side, n):
    """int dl1 dl2 chi(r) phi(angle)/(D1 D2), chi = exp(-r^2); LL: D = (l1+l2 - i eta)(l2 - i eta), LR: (l1 - i eta)(l2 + i eta);
    contour theta -> theta + i kappa(theta) chosen so that both denominators move away from 0"""
    th = 2 * math.pi * np.arange(n) / n; s, c = (-1, math.pi / 8) if side == 'LL' else (1, -math.pi / 4)
    z = th + .5j * s * np.cos(th + c); dz = 1 - .5j * s * np.sin(th + c)
    a = np.cos(z) + np.sin(z) if side == 'LL' else np.cos(z); b = np.sin(z); sb = -1 if side == 'LL' else 1
    t, wt = panels(16, np.linspace(math.log(eta) - 14, 2, 40)); r = np.exp(t)[:, None]
    return (wt[:, None] * np.exp(-r * r) * phi(z) * dz / ((a - 1j * eta / r) * (b + sb * 1j * eta / r))).sum() * 2 * math.pi / n
def partC():
    print('C. two Wilson denominators, amplitude chi(r) phi(l1+/l2+) near l1+ = l2+ = 0; phi symmetric in the two gluons')
    for side in ('LL', 'LR'):
        for name, phi in (('phi = 1', lambda z: 1 + 0 * z), ('phi = 1 + sin(2 theta)/2', lambda z: 1 + np.sin(2 * z) / 2)):
            v = [wil(e, phi, side, 400) for e in (1e-2, 1e-4, 1e-6, 1e-8)]
            print('  %s %-26s eta 1e-2, 1e-4, 1e-6, 1e-8: %s   (n = 200: %.0e)' % (side, name, '  '.join('%.4f%+.4fi' % (x.real, x.imag) for x in v), abs(v[1] - wil(1e-4, phi, side, 200))))
if __name__ == '__main__': partA(); partB(); partC()
