#!/usr/bin/env python3
"""B62 step 1: full T1V / T0T1V UV cancellation at factorTerm (B68 (A)) kinematics.
Run python3 -B scripts/b62_full_check.py (SymPy), from scripts/ or the repo root.

`Term.factorTerm` sets `kin.leadingPower`, so the hard factors see `Kin.projectorP = (P+, 0, 0)` (massless
target) and `Kin.q = photonMom P+ 0 x Q = (-x P+, Q^2/(2 x P+), 0)`. b65_check.py already uses this
massless q (x P+ = 1, Q^2 = 5/2) but a massive projector vector P = (2, 1/2, 0, 0). Here P -> (2, 0, 0, 0)
in the [GE.E7] photon projector (pt2, photons, born), before b65_check_ac (which copies born) and
b65_check_nc_lean (Lean's T0T1V closed form, single projection at the target row) are loaded; then the
b65_check_nc_lean checks (UV coefficients u^0, u^2 of -T1V + T0T1V(Lean) cancel, regions, endpoints,
total pole) are rerun unchanged. Also reruns them in the massive frame for comparison.
"""
import os
import runpy
import sys
from contextlib import redirect_stdout
from io import StringIO

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

with redirect_stdout(StringIO()):
    import b65_check as B

mode = sys.argv[1] if len(sys.argv) > 1 else 'massless'
if mode == 'massless':
    B.P = (2, 0, 0, 0)
    B.pt2 = B.dot(B.P, B.P) + B.dot(B.P, B.q)**2 / (-B.dot(B.q, B.q))
    B.photons = [(B.R(sign, 2), gamma, gamma)
                 for sign, gamma in zip((-1, 1, 1, 1), (B.g0, B.g1, B.g2, B.g3))]
    B.photons.append((1/(2*B.pt2), B.sl(B.P), B.sl(B.P)))
    B.born = sum(weight * B.sp.trace(right * B.sl(B.Khat) * left * B.gm/2)
                 for weight, left, right in B.photons)
print(f'frame: {mode}, projector P = {B.P}, q = {B.q}, pt2 = {B.pt2}, born = {B.sp.simplify(B.born)}')
g = runpy.run_path(os.path.join(HERE, 'b65_check_nc_lean.py'), run_name='__main__')
# Direct comparison of the UV ray coefficients of T1V and T0T1V(Lean) (both enter with sign -1, +1).
_, F1 = g['term']('V', (1,), None)
_, F2 = g['term']('V', (1,), 'lean')
a1, a2 = B.ray_series(F1), B.ray_series(F2)
d = [B.sp.simplify(B.sp.cancel(a1[j] - a2[j])) for j in range(3)]
print(f'5. T1V - T0T1V(Lean) UV coefficients [u^0, u^1, u^2] = {d}')
avg = [B.sp.factor(g['AC'].avg(x)) for x in d]
print(f'   ray averages = {avg}')
print('STEP1:', 'PASS' if all(x == 0 for x in avg) and g['ok'] else 'FAIL')
