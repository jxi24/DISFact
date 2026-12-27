#!/usr/bin/env python3
"""B67 E.h2 step 1 (agent-p3-k2-eh2, 2026-12-20): xi != 1 on the light-front l- side.

Lean's covariant gluon line [GE.E23] (`gluonTermsD`, last branch) is
  s * (g - (1 - xi) k k / sqD),   s = -+ i / (k^2 +- i eta)   (`feynmanDenom`, with eta),
and `sqD` [GE.E21c] = k^2 WITHOUT i eta.  So the gauge term is k k / ((k^2 + i eta) k^2): a simple
pole of the l- integrand ON the real axis (k^2 is linear in l- with slope 2k+), not a double pole.
[LF.27a] `minusValue` is lim_{eps->0+} of a Bochner integral of lfDamp * F; F is then not integrable,
so each damped integral is 0 (`integral_undef`) and the LF value of every xi != 1 term is 0.
With i eta also in the second factor (double pole) [LF.27a] is fine: closing upwards gives the
residue sum.  Scalar one-loop self-energy-like model, fixed l+ in (0, k+), fixed l_T:
  A = 2 l+ m - lT^2 (gluon), B = 2(k+ - l+)(k- - m) - (kT - lT)^2 (quark), m = l-.
Run: python3 -I scripts/b67_xi_lf_check.py
"""
import math, cmath

kp, km, kT = 1.0, 0.3, (0.4, 0.0)
lp, lT, eta = 0.4, (0.7, 0.2), 0.05
lT2 = lT[0]**2 + lT[1]**2
d2 = (kT[0]-lT[0])**2 + (kT[1]-lT[1])**2
A = lambda m: 2*lp*m - lT2
B = lambda m: 2*(kp-lp)*(km-m) - d2
mB = km - (d2 - 1j*eta)/(2*(kp-lp))          # quark pole, upper half plane
mA = (lT2 - 1j*eta)/(2*lp)                     # gluon pole, lower half plane
m0 = lT2/(2*lp)                                # real pole of 1/sqD

def damped(F, eps, N=400000, c=0.0, s=1.0):
    """int dm F(m)/(1 - i eps m) via m = c + s tan(th), midpoint rule."""
    tot = 0j; h = math.pi/N
    for j in range(N):
        th = -math.pi/2 + (j+0.5)*h
        m = c + s*math.tan(th)
        tot += F(m)/(1 - 1j*eps*m) * s/math.cos(th)**2
    return tot*h

print("(a) double pole (i eta in both gluon factors): damped integral -> 2 pi i Res_upper")
for deg in (0, 1, 2):
    F = lambda m, d=deg: m**d/((A(m)+1j*eta)**2*(B(m)+1j*eta))
    res = mB**deg/((A(mB)+1j*eta)**2*(-2*(kp-lp)))
    exact = 2j*math.pi*res
    for eps in (1e-2, 1e-3):
        v = damped(F, eps, c=m0, s=0.05)
        print(f"  deg {deg} eps {eps:g}: damped {v:.6f}  residue {exact:.6f}  |diff| {abs(v-exact):.1e}")

print("(b) Lean form 1/((A + i eta) A (B + i eta)): int_{|m-m0|>delta} |F| dm")
F = lambda m: 1/((A(m)+1j*eta)*A(m)*(B(m)+1j*eta))
pref = 2/(abs(1j*eta)*2*lp*abs(B(m0)+1j*eta))
for delta in (1e-2, 1e-4, 1e-6):
    # log-spaced grid on both sides plus tan tails
    tot = 0.0; N = 200000
    for sgn in (1, -1):
        a, b = math.log(delta), math.log(50.0)
        h = (b-a)/N
        for j in range(N):
            x = math.exp(a+(j+0.5)*h)
            tot += abs(F(m0+sgn*x))*x*h
    print(f"  delta {delta:g}: {tot:.4f}   (log growth coefficient {pref:.4f} per unit ln(1/delta))")
print("  -> not integrable: Bochner integral = 0, minusValue = 0 for xi != 1 (any eps, eta).")
