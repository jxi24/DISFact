"""B67 / N1c-eta: is the eta -> 0+ limit of the N1 shell average controlled by H3 (Holder only)?

ERBL region 0 < l+ < k1+, k2+ - l+ < 0 (k2 = k1 + q).  The l- integral is the residue at p = k1 - l,
p^2 = 0.  There l^2 = 2 l+ (k- - a) with a real, (p+q)^2 < 0 does not depend on k-.  So the outer
k- integral (target leg) is  int T(k-) N /(k- - a + i eta)^n dk-,  n = 1 (Feynman), 2 (xi != 1).
(1) N at the double pole, lslash (p+q)slash g^mu pslash lslash, is not zero.
(2) a = A - c cos(phi), c ~ sqrt(1-sigma); the phi average of (w - c cos phi + i eta)^-n is
    ((w+i eta)^2-c^2)^(-1/2) (n=1), (w+i eta)((w+i eta)^2-c^2)^(-3/2) (n=2).
    Test function T = |w-1|^alpha exp(-(w-1)^2), Holder alpha, kink at the edge c(sigma=0) = 1.
"""
import numpy as np
from mpmath import mp, mpf, quad, exp, sqrt, log
mp.dps = 25
I2 = np.eye(2); s = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])]
g0 = np.kron(np.diag([1., -1]), I2); g = [np.kron(np.array([[0, 1], [-1, 0]]), x) for x in s]


def sl(v):  # v = (plus, minus, x, y)
    e, z = (v[0] + v[1]) / 2**.5, (v[0] - v[1]) / 2**.5
    return e * g0 - v[2] * g[0] - v[3] * g[1] - z * g[2]


def dot(a, b): return a[0]*b[1] + a[1]*b[0] - a[2]*b[2] - a[3]*b[3]


q = np.array([-.5, 4., 0, 0]); kp, kT, lp = .3, np.array([.4, 0.]), .1
for tt in (20., 200.):
    lT = tt**.5 * np.array([np.cos(.7), np.sin(.7)])
    pT = kT - lT; pp = kp - lp
    p = np.array([pp, pT @ pT / (2*pp), *pT]); l = np.array([lp, tt/(2*lp), *lT])
    M = sl(l) @ sl(p+q) @ g[0] @ sl(p) @ sl(l)
    print(f"tt={tt}: l^2={dot(l,l):.1e} p^2={dot(p,p):.1e} (p+q)^2={dot(p+q,p+q):.3g}"
          f" k-=a={l[1]+p[1]:.4g} |N|={np.abs(M).max():.3g}")


def T(w, al): return abs(w-1)**al * exp(-(w-1)**2)
def K(w, c, eta, n):
    z = mp.mpc(w, eta); r = sqrt(z-c)*sqrt(z+c)
    return 1/r if n == 1 else z/r**3
def G(c, eta, n, al):
    pts = [mpf(-8), -c-mpf('.1'), -c, -c+mpf('.1'), 0, c-mpf('.01')]
    e = max(eta, mpf(10)**-14)
    near = sorted({c, mpf(1)} | {x + sg*d for x in (c, mpf(1)) for sg in (1, -1)
                                 for d in (e, 10*e, mpf(10)**-8, mpf(10)**-6, mpf(10)**-4, mpf('.003'))})
    pts = sorted({x for x in pts if x < near[0]} | set(near) | {mpf('1.2'), mpf(2), mpf(8)})
    return quad(lambda w: T(w, al)*K(w, c, eta, n), pts, maxdegree=8)


print("(a) n=2 (xi != 1), sigma=0: |G_eta(0)|; local slope d ln|G|/d ln eta, predicted alpha-1/2 < 0")
for al in (mpf('.2'), mpf('.3')):
    v = [abs(G(mpf(1), mpf(10)**-k, 2, al)) for k in range(3, 9)]
    print(" alpha", al, [f"{float(x):.4g}" for x in v],
          "slopes", [f"{float(log(v[i+1]/v[i])/log(mpf('.1'))):.3f}" for i in range(5)])
print("(b) n=1 (xi = 1), eta = 1e-14: |G(sigma)-G(0)|/sigma; slope of the difference, predicted 1/2+alpha")
for al in (mpf('.2'), mpf('.3')):
    e = mpf(10)**-14; G0 = G(mpf(1), e, 1, al)
    d = [(mpf(10)**-k, abs(G(sqrt(1-mpf(10)**-k), e, 1, al)-G0)) for k in range(2, 8)]
    print(" alpha", al, [f"{float(y/x):.4g}" for x, y in d],
          "slopes", [f"{float(log(d[i+1][1]/d[i][1])/log(mpf('.1'))):.3f}" for i in range(5)])
