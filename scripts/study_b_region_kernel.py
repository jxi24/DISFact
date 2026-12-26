#!/usr/bin/env python3
"""[P4.h13 region], C1 x f0: the region evaluator for T_{T} against w * kernel * f0, absolute normalization.  numpy only, about 1 min.
Run: OMP_NUM_THREADS=1 python3 -I scripts/study_b_region_kernel.py          Notes: NOTES/study-p4k2-kernel.md
Transliterated by hand: termEvalDBlobAt [GE.E29l], hardMapBlob [GE.E29k], cutJac [GE.E14a], hardValueOne [GE.E29n] (k^- outside, Lebesgue l^+),
photonSplit [GE.E23b], pair projection (gamma^-/2) tr(gamma^+/2 Phi).  Not run: enumeration, routing, labelling factor (set to 1), colour (C_F divided out).
Partner: Rval / vertex of p4_k2_end_to_end.py (exact d-dimensional traces, partonic side).
"""
import math, os
import numpy as np
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__))
E2E = {}
src = open(os.path.join(here, 'p4_k2_end_to_end.py')).read()
assert src.rstrip().endswith('\nmain()')
exec(compile(src.rstrip()[:-len('main()')], 'e2e', 'exec'), E2E)
trace, real_profile, Rval, vertex = (E2E[k] for k in ('trace', 'real_profile', 'Rval', 'vertex'))
PI, G = math.pi, math.gamma
x, Q, Pp, m = 0.3, 2.0, 1.7, 0.8
qp, qm = -x * Pp, Q * Q / (2 * x * Pp)
W = {1: 1.0, 2: x}
CASES = (('ladder', 'a'), ('outer (both)', 'b'), ('struck none', 'c'))

def gl(a, b, n):
    t, w = np.polynomial.legendre.leggauss(n); return a + (b - a) * (t + 1) / 2, w * (b - a) / 2

def rho(xi, km, kT2):
    """tr[(gamma^+/2) Phi], summed over colour; does not factorize; support k^- < 0, 0 < xi < 1 (as spacelikeQuarkTarget)"""
    k2 = 2 * xi * Pp * km - kT2
    ok = (xi > 0) & (xi < 1); y = np.where(ok, xi, 0.5)
    return np.where(ok, y ** 0.5 * (1 - y) ** 3 * np.clip(-km, 0, 1) * np.exp(-(np.abs(k2) + kT2) / m ** 2), 0.0)

def outer_nodes(n=36):
    a, wa = gl(0, 1, n); b, wb = gl(1, 30, n); km = -np.concatenate([a, b]); wk = np.concatenate([wa, wb])
    t, wt = gl(0, 9 * m * m, n)
    return km[:, None], t[None, :], wk[:, None] * wt[None, :] * PI      # dk^- d^2k_T = dk^- pi dk_T^2

KM, KT, WO = outer_nodes()
def f0(xi):                                                             # collinsTreePdf
    return np.array([(WO * rho(np.float64(v), KM, KT)).sum() for v in np.atleast_1d(xi)]) / (2 * PI) ** 4

def dotter(vecs):
    """vecs: name -> (plus, minus, lT) with lT^2 = t along one direction"""
    def dot(a, b):
        s = 0.0
        for i, ci in a.items():
            for j, cj in b.items():
                u, v = vecs[i], vecs[j]; s = s + float(ci) * float(cj) * (u[0] * v[1] + u[1] * v[0] - u[2] * v[2])
        return s
    return dot
V, A, M = E2E['V'], ('i', 'a'), ('i', 'm')

def split(d, i):                                                        # massless hadron projector: P = (Pp, 0, 0)
    Pq = Pp * qm; Pt2 = Pq ** 2 / Q ** 2
    return (1 / (d - 2), 1 / ((d - 2) * Pt2)) if i == 1 else (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2))

def proj(mk, d, dot, i):
    a, b = split(d, i); return -a * trace(mk(M, M), d, dot) + b * trace(mk(V(P=1), V(P=1)), d, dot)

def H_real(part, kp, lp, lT, d, i):
    """hard factor with rho * gamma^-/2 on the target lines, at khat = (kp, 0, 0), l on shell, evaluator variables"""
    lm = lT ** 2 / (2 * lp)
    vec = {'n': (1.0, 0.0, 0.0), 'k': (kp, 0.0, 0.0), 'q': (qp, qm, 0.0), 'l': (lp, lm, lT), 'P': (Pp, 0.0, 0.0)}
    dot = dotter(vec); n, K, kc, S = V(n=1), V(k=1, q=1), V(k=1, q=1, l=-1), V(k=1, l=-1)
    S2, K2 = dot(S[1], S[1]), dot(K[1], K[1])
    if part == 'a': t = proj(lambda r, s: [kc, r, S, A, n, A, S, s], d, dot, i) / S2 ** 2
    if part == 'b': t = 2 * proj(lambda r, s: [kc, A, K, r, n, A, S, s], d, dot, i) / (K2 * S2)
    if part == 'c': t = proj(lambda r, s: [kc, A, K, r, n, s, K, A], d, dot, i) / K2 ** 2
    return -t / 2                                                       # cut gluon -g; gamma^-/2

def born(i):
    """tree region term, anchor of the normalization: must be w * (1/2, 1) * f0(x)"""
    dot = dotter({'n': (1.0, 0.0, 0.0), 'k': (x * Pp, 0.0, 0.0), 'q': (qp, qm, 0.0), 'P': (Pp, 0.0, 0.0)})
    h = proj(lambda r, s: [V(k=1, q=1), r, V(n=1), s], 4.0, dot, i) / 2
    return (2 * PI) ** -4 * PI / qm / (4 * PI) * h * (WO * rho(np.float64(x), KM, KT)).sum()

def region_real(part, i, eps, n=48, mu=1.0, wrong=None, reorder=False):
    """evaluator: outside (k^-, k_T), inside l^+ (Lebesgue) and l_T in 2 - 2 eps dimensions; no change to (xi, u)"""
    d = 4 - 2 * eps
    # l^+ = (1 - x) Pp a^p, l_T^2 = tmax(l^+) sin-type grid; only node clustering, integrand in evaluator variables
    p = 1 / (-eps) if eps > -0.5 else 2.0
    a, wa = gl(0, 1, n); lp = (1 - x) * Pp * a ** p; wl = wa * (1 - x) * Pp * p * a ** (p - 1)
    b, wb = gl(0, 1, n); s = b ** p / (b ** p + (1 - b) ** p)           # l^- = s q^-: the support of theta(q^- - l^-)
    ds = wb * p * (b * (1 - b)) ** (p - 1) / (b ** p + (1 - b) ** p) ** 2
    LP, S = np.meshgrid(lp, s, indexing='ij'); t = 2 * LP * S * qm
    Wt = wl[:, None] * ds[None, :] * 2 * LP * qm * t ** (-eps) * PI ** (1 - eps) / G(1 - eps)       # d^{2-2eps} l_T
    lm = t / (2 * LP); kh = LP + x * Pp + (0 if wrong == 'khat' else t / (2 * (qm - lm)))
    ok = (kh < Pp) & (kh > 0); LP1, t1, kh1, lm1, Wt1 = LP[ok], t[ok], kh[ok], lm[ok], Wt[ok]
    h = H_real(part, kh1, LP1, np.sqrt(t1), d, i) * Wt1 * (PI / LP1) * (PI / (qm - lm1))
    pre = (2 * PI) ** (-8 + 2 * eps) * mu ** (2 * eps) * (4 * PI) ** 2 / (4 * PI)
    tot = 0.0
    for r in range(0, KM.shape[0]):                                     # inner integral at each (k^-, k_T)
        inner = (h[:, None] * rho(kh1[:, None] / Pp, KM[r, 0], KT[0][None, :])).sum(0)
        tot += (WO[r] * inner).sum()
    return pre * tot

def kernel_side(part, i, eps, n=60, mu=1.0):
    pr = real_profile(Fr(eps).limit_denominator(1000), i, mu / Q, part)  # e2e has Q = 1
    p = 1 / (-eps); a, wa = gl(0, 1, n); z = 1 - (1 - x) * a ** p; w = wa * (1 - x) * p * a ** (p - 1)
    wt = 1 if i == 2 else 0
    vals = np.array([Rval(pr, eps, v, wt) for v in z])
    return W[i] * (w * vals * f0(x / z) / z).sum()

def virtual(i, eps, eta, n=1200, mu=1.0, check=False):
    """hard factor of the vertex left of the cut / Born: l^- residue, l_T by continuation in the dimension, l^+ Lebesgue, i0 = eta kept"""
    d = 4 - 2 * eps; kp = x * Pp
    def N(X, t, lm):
        dot = dotter({'n': (1.0, 0.0, 0.0), 'k': (kp, 0.0, 0.0), 'q': (qp, qm, 0.0), 'l': (X * kp, lm, np.sqrt(t + 0j)), 'P': (Pp, 0.0, 0.0)})
        K, k1, k2 = V(k=1, q=1), V(k=1, q=1, l=-1), V(k=1, l=-1)
        return proj(lambda r, s: [K, A, k1, r, k2, A, V(n=1), s], d, dot, i)
    B = proj(lambda r, s: [V(k=1, q=1), r, V(n=1), s], d, dotter({'n': (1.0, 0, 0), 'k': (kp, 0, 0), 'q': (qp, qm, 0), 'P': (Pp, 0, 0)}), i)
    if check:                                                           # l^- residue against direct quadrature
        X, t, e = 0.37, 0.9, 0.4; th = (np.arange(200000) + .5) / 200000 * PI - PI / 2; lm = np.tan(th); jac = (1 + lm ** 2) * PI / 200000
        D = (2 * X * kp * lm - t + 1j * e) * (2 * X * kp * (lm - qm) - t + 1j * e) * (-2 * (1 - X) * kp * lm - t + 1j * e)
        ls = -(t - 1j * e) / (2 * (1 - X) * kp)
        res = 2j * PI * N(X, t, ls) / ((2 * X * kp * ls - t + 1j * e) * (2 * X * kp * (ls - qm) - t + 1j * e) * (-2 * (1 - X) * kp))
        return (N(X, t, lm) / D * jac).sum(), res
    u = np.linspace(-3.2, 3.2, n); e = np.exp(PI * np.sinh(u) / 2); X = e / (e + 1 / e); X1 = 1 / (1 + e * e)
    wX = (u[1] - u[0]) * PI / 2 * np.cosh(u) * 2 * X * X1; keep = (X > 1e-14) & (X1 > 1e-14); X, X1, wX = X[keep], X1[keep], wX[keep]
    a1 = -1j * eta; De = X * X1 * Q * Q; a2 = a1 + De
    # after the residue: D1 = -(t + a1)/X1, D2 = -(t + a2)/X1, third -2 X1 kp; numerator at t = -a1, -a2 (partial fractions)
    lms = lambda t: -(t + a1) / (2 * X1 * kp)
    n1, n2 = N(X, -a1, lms(-a1)), N(X, -a2, lms(-a2))
    g = lambda a: PI ** (1 - eps) / G(1 - eps) * G(eps) * G(1 - eps) * np.exp(-eps * np.log(a + 0j))    # int d^{2-2eps}l_T 1/(t + a)
    val = (n1 * g(a1) - n2 * g(a2)) / De
    pref = -1j * (4 * PI) ** 2 * mu ** (2 * eps) * (2 * PI) ** (-(4 - 2 * eps)) * 2j * PI
    return pref * (wX * kp * X1 ** 2 / (-2 * X1 * kp) * val).sum() / B

if __name__ == '__main__':
    print('0. Born anchor: evaluator / (w * B * f0(x)), expected 1')
    for i in (1, 2): print(f'   F{i}: {born(i) / (W[i] * (0.5 if i == 1 else 1) * f0(x)[0]):.12f}')
    print('1. Real cuts: evaluator / kernel side, both / C_F (n = nodes per inner direction)')
    for eps in (-0.3, -0.45):
        for name, part in CASES:
            for i in (1, 2):
                k = kernel_side(part, i, eps); r = [region_real(part, i, eps, n) for n in (24, 40, 56)]
                print(f'   eps={eps} F{i} {name:13s} kernel {k:+.8e}  ratio ' + ' '.join(f'{v / k:.8f}' for v in r), flush=True)
    k = kernel_side('a', 2, -0.3)
    print(f'   control, khat^+ without l_T^2/2(q^- - l^-): ratio {region_real("a", 2, -0.3, 40, wrong="khat") / k:.5f}  (must differ from 1)')
    print('2. Virtual vertex, one side, at i0 = eta, against F_V of the partonic side')
    a, b = virtual(2, -0.3, 0, check=True); print(f'   l^- residue vs quadrature: {a:.9f} {b:.9f}')
    for eps in (-0.3, -0.45):
        for i in (1, 2):
            fv = vertex(Fr(eps).limit_denominator(1000), i, 1 / Q) / 2 / (0.5 if i == 1 else 1)
            v = [virtual(i, eps, 10.0 ** -k) for k in (3, 6, 9, 12)]
            print(f'   eps={eps} F{i}: F_V {fv:+.8f}  |V(eta)/F_V - 1|, eta=1e-3,-6,-9,-12: ' + ' '.join(f'{abs(z / fv - 1):.1e}' for z in v) +
                  f'   nodes 1200/2400 {abs(virtual(i, eps, 1e-9, 2400) / v[2] - 1):.0e}')
    for eps in (0.2,):
        v = [abs(virtual(2, eps, 10.0 ** -k)) for k in (3, 6, 9)]
        print(f'   control, Re eps = +0.2: |V(eta)| = ' + ' '.join(f'{z:.3g}' for z in v) + '  (no limit: only the continuation exists)')
