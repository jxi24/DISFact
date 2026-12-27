#!/usr/bin/env python3
"""B62 A6.5 check: the K-gluon momentum k = p4 moves with the free minus component (UVCancelVertexLeftK).
Run python3 -B scripts/b62_movingk_check.py (SymPy), from scripts/ or the repo root.

In b65_check.upper_residue (T1V) and b65_check_nc_lean.lean_t0t1v (T0T1V(Lean)) the K-gluon numerator is
slash(l)/l+ with l = loop = (l+, pole, l_T): the minus component is the residue value, so k moves with the
free minus component (Lean: k(m) = k(0).minusShift (m s4) evaluated at the pole). This script recomputes both
residues with k = l (moving) and, for contrast, with k = (l+, 0, l_T) (fixed minus component), in the massless
factorTerm frame of b62_full_check.py, and compares the UV ray coefficients u^0, u^1, u^2 (value and first
two derivatives of g1 - g2 at u = 0) of T1V - T0T1V(Lean).
"""
import os
import sys
from contextlib import redirect_stdout
from io import StringIO

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with redirect_stdout(StringIO()):
    import b65_check as B
    import b65_check_ac as AC

B.P = (2, 0, 0, 0)
B.pt2 = B.dot(B.P, B.P) + B.dot(B.P, B.q)**2 / (-B.dot(B.q, B.q))
B.photons = [(B.R(sign, 2), gamma, gamma) for sign, gamma in zip((-1, 1, 1, 1), (B.g0, B.g1, B.g2, B.g3))]
B.photons.append((1/(2*B.pt2), B.sl(B.P), B.sl(B.P)))
p = sp.Symbol('p', positive=True)
u, c, s, eta = B.u, B.c, B.s, B.eta


def residue(outer, nested, moving):
    slope = -2*(outer[0]-p)
    pole = outer[1] - (outer[2]**2 - 2*outer[2]*c/u + u**-2 - sp.I*eta)/(2*(outer[0]-p))
    loop = (p, pole, c/u, s/u)
    k = loop if moving else (p, 0, c/u, s/u)
    propagator = B.sl(B.sub(outer, loop))/slope
    y = B.sub(B.Khat, (p, 0, 0, 0))
    res = 0
    for w, left, right in B.photons:
        hard = right*B.sl(B.Khat)*B.sl(k)*B.sl(y)*left/(p*B.den(y))
        if nested:
            res += w*B.contract(hard*propagator*B.gp, [], B.target_row)
        else:
            res += w*B.contract(hard, [], B.target_row)
    if not nested:
        res *= sp.trace(B.gp/2*propagator*B.gp*B.target)
    return sp.cancel(res/B.den(loop)).subs(s**2, 1-c**2)


ok = True
for moving in (True, False):
    r1 = residue(B.mapped, False, moving)   # T1V
    r2 = residue(B.hat, True, moving)       # T0T1V(Lean)
    assert sp.cancel(sp.I*eta*r1).subs(eta, 0) == 0 and sp.cancel(sp.I*eta*r2).subs(eta, 0) == 0
    a1 = B.ray_series(sp.cancel(r1).subs(eta, 0))
    a2 = B.ray_series(sp.cancel(r2).subs(eta, 0))
    d = [sp.simplify(sp.cancel(a1[j] - a2[j])) for j in range(3)]
    avg = [sp.factor(AC.avg(x)) for x in d]
    tag = 'moving k = p4(m)' if moving else 'fixed k (minus = 0)'
    print(f'{tag}: T1V - T0T1V(Lean) UV coefficients [u^0, u^1, u^2] = {d}; ray averages = {avg}')
    if moving:
        ok = all(x == 0 for x in d)
print('A6.5 (moving k):', 'PASS' if ok else 'FAIL')
