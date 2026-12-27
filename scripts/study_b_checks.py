#!/usr/bin/env python3
"""[P4.h14.e], [P4.h15], [P4.h16] at k = 2: small checks.  numpy only, some seconds.
Run: OMP_NUM_THREADS=1 python3 -I scripts/study_b_checks.py          Notes: NOTES/study-p4k2-kernel.md
"""
import math, os
import numpy as np
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__)); E = {}
src = open(os.path.join(here, 'p4_k2_end_to_end.py')).read().rstrip()
assert src.endswith('\nmain()'); exec(compile(src[:-len('main()')], 'e2e', 'exec'), E)
PI, G = math.pi, math.gamma
real, real_profile, Rval, Rint, vertex, conv, S, Pplus, pairing, textbook, limit = (E[k] for k in
    'real real_profile Rval Rint vertex conv S Pplus pairing textbook limit'.split())
f = lambda y: y ** 0.7 * (1 - y) ** 3 if y < 1 else 0.0
x = 0.3

print('1. F1 = F2/(2z) - L, exact in d: trace difference / [8(1 - eps) z (1 - u)] per graph (expected 1, 0, 0)')
for part in 'abc':
    r = []
    for z, u, e in ((Fr(2, 5), Fr(1, 3), Fr(1, 11)), (Fr(4, 7), Fr(3, 5), Fr(-1, 7)), (Fr(1, 9), Fr(7, 8), Fr(2, 13))):
        r.append((real(z, u, e, 2, part) / (2 * z) - real(z, u, e, 1, part)) / (8 * (1 - e) * z * (1 - u)))
    print('  ', part, *r)
def B(a, b): return G(a) * G(b) / G(a + b)
def L(z, e, mu): return S(e) * mu ** (2 * e) * ((1 - z) / z) ** (-e) * 4 * (1 - e) * z * B(2 - e, 1 - e)
print('   L_eps(z) closed form against R1, R2 profiles; eps -> 0 value 2z')
for e in (Fr(1, 7), Fr(-1, 9)):
    p1, p2 = real_profile(e, 1, 1.3), real_profile(e, 2, 1.3)
    for z in (0.2, 0.85): print(f'   eps={e} z={z}: {Rval(p2, float(e), z, 1) / 2 - Rval(p1, float(e), z):.12f} {L(z, float(e), 1.3):.12f}   L_0 = {L(z, 0.0, 1.3):.6f}')
print('   vertex F1/F2 (expected 1/2):', vertex(Fr(1, 7), 1, 1.3) / vertex(Fr(1, 7), 2, 1.3))

print('2. delta coefficient, F2, units C_F: R + V (expected 0); with counterterms 2 d1 - d2(cut line) - d2(residue)')
for e in (Fr(1, 7), Fr(-1, 9), Fr(1, 50)):
    fe = float(e); d = Rint(real_profile(e, 2, 1.3), fe, 1) + vertex(e, 2, 1.3); d2 = -S(fe) / fe
    print(f'   eps={e}: R + V = {d:+.2e}   + ct(d1 = d2) = {d + 2 * d2 - d2 - d2:+.2e}   control, residue dropped: {d + 2 * d2 - d2:+.4f}')

print('3. Z^(1) is not fixed by Valid + FiniteFor T.  (a) moving bump b_eps = 1/|eps| on (z0 - |eps|, z0), added to Z.reg')
z0 = 0.6
def bump(e, g, y):                                       # conv <0, 0, b_eps> g y
    lo, hi = max(y, z0 - e), z0
    if hi <= lo: return 0.0
    t, w = np.polynomial.legendre.leggauss(40); z = lo + (hi - lo) * (t + 1) / 2
    return float((w * (hi - lo) / 2 * np.array([g(y / v) / v for v in z])).sum()) / e
print('   conv(b_eps) f (x) at eps = 1e-1,-2,-3,-4:', *(f'{bump(10.0 ** -k, f, x):.6f}' for k in (1, 2, 3, 4)), f'  f(x/z0)/z0 = {f(x / z0) / z0:.6f}')
print('   at fixed z = 0.59 the bump is', *(f'{(1 / e if z0 - e < 0.59 < z0 else 0):.0f}' for e in (1e-1, 1e-2 * 1.1, 1e-3, 1e-4)), ' (0 near eps = 0: still a pure pole at each z)')
g = lambda e: (lambda t: t[0] - t[1])(pairing(e, 2, 1.0, 1.0, f, x, 1, True)); c1 = limit(g)
print(f'   C1 x f0 of [P4] left side: {c1:.6f}; coeff would have to contain f(x/z0)/z0 (an atom at z0), no CoeffFn: chooseCoeff = 0')
print('   (b) flavour mixing, f_u = f_d: Z_uu = std + D, Z_ud = -D, D = S/eps delta: pdf_u change, pairing change for target u (B_u = 4/9, B_d = 1/9, F2)')
for e in (0.1, 0.01, 0.001): print(f'   eps={e}: pdf {S(e) / e * f(x) - S(e) / e * f(x):.1f}   pairing {-4 / 9 * S(e) / e * f(x):+.4f}')

print('4. Pairing with Hoelder f from smooth f: conv C f (x) = f(x) conv C 1 (x) + int_x^1 (plus + reg)(z) (f(x/z) - f(x))/z dz')
pl, rg = (lambda z: (4 * math.log(1 - z) - 3) / (1 - z)), (lambda z: -2 * (1 + z) * math.log(1 - z) + 6 + 4 * z)
h = lambda y: abs(y - x) ** 0.5 * (1 - y) if y < 1 else 0.0; h1 = lambda y: 1.0 + h(y)
one = conv(-2.0, pl, rg, lambda y: 1.0, x)
rhs = h1(x) * one + E['quad'](lambda z: (pl(z) + rg(z)) * (h1(x / z) - h1(x)) / z, x, 1)
print(f'   {conv(-2.0, pl, rg, h1, x):.7f} {rhs:.7f}   control, f(x) term without conv C 1: {rhs - h1(x) * one:.7f}')

print('5. couplingPow 1 2 of #226: z1 r (1 - r), r = rho^(-2 eps), z1 = -b0 S/eps -> -b0 ln(rho^2)')
b0, rho = 9.0, 0.6
for e in (1e-2, 1e-4): r = rho ** (-2 * e); print(f'   eps={e}: {-b0 * S(e) / e * r * (1 - r):.5f}  expected {-b0 * math.log(rho ** 2):.5f}')
