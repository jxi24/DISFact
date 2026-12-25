#!/usr/bin/env python3
"""B99 (A), check 1: dim-reg value of C_{T,x}V in the l^- order (l^+ by residues, then l_T in 2 - 2 eps dimensions,
then l^-) against the l^+ order, at k_T != 0.  Run: python3 -B scripts/b99_dimreg_order.py

I = int dl^+ dl^- d^{2-2e}l_T (k^+ - l^+) / [(l^2+i0) ((k-l)^2+i0) (-l^+ + i0)],  k^+ > 0, k^- = -K < 0, M = k_T^2 + 2 k^+ K = -k^2.
Every value below is divided by 2 pi i.  The l_T integral is done directly in polar coordinates (k_T-parallel component in 1,
the rest in 1 - 2e dimensions), without Feynman parameters.  The proof for all k_T is in NOTES/design-region-variables.md, section 7.
Convergence: l^- > 0 needs e < 0 (l_T -> 0) and is continued at l^- -> inf; k^- < l^- < 0 needs e > 0 (UV) and is continued by
subtracting 1/(2K((l_T - w k_T)^2 + m^2)).
"""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss
G = math.gamma; B = lambda a, b: G(a) * G(b) / G(a + b)
import sys
NA, NR = (int(x) for x in sys.argv[1:3]) if len(sys.argv) > 2 else (48, 24)      # quadrature orders, for the convergence test
X, W = leggauss(NA); XY, WY = leggauss(NR)
S7 = lambda u: u ** 4 * (35 - 84 * u + 70 * u ** 2 - 20 * u ** 3); DS7 = lambda u: 140 * u ** 3 * (1 - u) ** 3
U = (X + 1) / 2; TH = math.pi * S7(U); WT = W * math.pi * DS7(U) / 2

def polar(f, e, ylo, yhi, marks):
    """int d^{2-2e}l_T f(a, t), a = component along k_T, t = l_T^2."""
    n1 = 1 - 2 * e; Om = 2 * math.pi ** (n1 / 2) / G(n1 / 2); tot = 0.0
    p = sorted({ylo, yhi, *[m for m in marks if ylo < m < yhi]}); edges = []
    for a, b in zip(p, p[1:]): k = max(1, int((b - a) / 1.5)); edges += [(a + (b - a) * i / k, a + (b - a) * (i + 1) / k) for i in range(k)]
    for a, b in edges:
        r = np.exp((a + b) / 2 + (b - a) / 2 * XY)[:, None]; v = f(r * np.cos(TH)[None], r * r)
        tot += float(np.sum((b - a) / 2 * WY[:, None] * r ** (2 - 2 * e) * WT[None] * np.sin(TH)[None] ** (-2 * e) * v))
    return Om * tot

def J(lm, kp, K, kT, e, sub=False):
    """sub: J minus its value at k_T = 0, with the difference taken under the integral (no rounding)."""
    lg = lambda x: 0.5 * math.log(x)
    if lm > 0:                                              # only the pole l^+ = 0 of 1/(-l^+ + i0) is above
        A = 2 * kp * (K + lm); f = lambda a, t: -kp / (t * (A + t - 2 * a * kT + kT * kT)); s = lg(A + kT * kT)
        if sub: f = lambda a, t: -kp / t * (2 * a * kT - kT * kT) / ((A + t - 2 * a * kT + kT * kT) * (A + t))
        return polar(f, e, s - 17 / -e * .5 - 4, s + 17, (s, lg(A)))
    b = -lm; w = b / K; m2 = kT * kT + 2 * kp * K            # minus the residue at the lower pole (k-l)^2 = 0
    def f(a, t):
        s = t - 2 * a * kT + kT * kT
        if w > 0.5: s, t, a = t, s, kT - a                                      # origin at l_T = k_T, where D peaks as w -> 1
        c = 2 * (K - b) * kp + s; R = t - 2 * w * a * kT + w * w * kT * kT; D = R + w * (1 - w) * m2      # 2 b c + 2 (K-b) t = 2 K D
        return (m2 * (1 - w * (1 - w)) / (D * (R + m2)) - 2 * (K - b) * kp / (c * D)) / (2 * K)   # s/(c 2KD) - 1/(2K(R + m2))
    s = lg(m2); lo = lg(w * (1 - w) * m2 + 1e-300)
    return polar(f, e, min(s, lo) - 14, s + 17 / (1 + e), (s, lo)) + math.pi ** (1 - e) * G(e) * m2 ** -e / (2 * K)

def quadr(F, a, b, n):
    return sum((b - a) / n / 2 * wy * F(a + (b - a) / n * (i + (x + 1) / 2)) for i in range(n) for x, wy in zip(XY, WY))

def minus_order(kp, K, kT, e):
    r = quadr(lambda u: J(-K * S7(u), kp, K, kT, e) * K * DS7(u), 0, 1, 2)          # k^- < l^- < 0; l^- < k^-: zero
    n = 2 - 2 * e; c = -kp * math.pi ** (n / 2) / G(n / 2) * math.pi / math.sin(-math.pi * e)
    s = math.log(K + kT * kT / (2 * kp)); F = lambda v: J(math.exp(v), kp, K, kT, e, True) * math.exp(v)
    r2 = 0.0 if kT == 0 else quadr(F, s - 26, s - 4, 3) + quadr(F, s - 4, s + 4, 3) + quadr(F, s + 4, s + 30 / (1 + e), 6)
    return r + r2 + c / (2 * kp) * (2 * kp * K) ** (-e) / e                          # int_0^inf dl^- of J(k_T = 0) = c (2k^+(l^- + K))^{-1-e}, continued from e > 0

def plus_order(kp, K, kT, e):
    """l^- residue at l^+ = x k^+: 1/(2 k^+ [(l_T - x k_T)^2 + x(1-x)M]); times -k^+ (1-x)/x dx."""
    return -math.pi ** (1 - e) / 2 * G(e) * (kT * kT + 2 * kp * K) ** (-e) * B(-e, 2 - e)

if __name__ == "__main__":
    worst = 0
    for kp, K in ((0.3, 0.4), (0.3, 2.5)):
        for kT in (0.0, 0.36, 1.5):
            for e in (-0.3, -0.45, -0.6):
                a, b = minus_order(kp, K, kT, e), plus_order(kp, K, kT, e); worst = max(worst, abs(a / b - 1))
                print(f"  k+ {kp} k- {-K} k_T {kT} eps {e}: l^- order {a:.10f}  l^+ order {b:.10f}  ratio-1 {a/b-1:.1e}", flush=True)
    print("worst", worst); assert worst < 1e-6
