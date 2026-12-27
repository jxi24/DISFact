#!/usr/bin/env python3
"""B62 step 5 (A): re-check of the h5k pair -T_{0,3} b (t1 = T1V) with +T_{0}(T_{0,3} b) (t2', correct order).
Run python3 -B scripts/b62_step5_t2_check.py (SymPy), from scripts/ or the repo root.

Lean data of t2' = approxTerm {0} t1, t1 = approxTerm {0,3} b (Approximator.lean, RG.11.d5/d7/d8):
  hardSub {0} = collinear on loop 0 (inflow of {0}: lines 0-3, 0-2 carry only k), identity on loop 1;
  momProj {0} t1: vertex 3 and lines 3-1, 3-4 get hardSub {0}; vertices 1,2,4 and lines 1-4, 4-2 keep
  hardSub {0,3} (collinear on both loops; diagonal substitutions commute); lines 0-3, 0-2 exact;
  addPair keeps t1's projection [.quark 2 1] (B65 (n)); kGluonsExcept {0} changes nothing (no gluon at 0).
  So t2' = {t1 with vsub 3, lsub 2, 6, 4, 9 := hardSub {0} o .}; old t2 (= approxTerm {0,3} (approxTerm {0} b))
  = {t2' with pairProj := [.quark 0 1]}.
(a) 4-d moving-k model (b62_movingk_check frame): t2' = T1V residue with outer = hat (line 3-1 sees khat - l).
(b) d-dim A6.5 data: the pair projection [.quark 2 1] puts line 3-1 inside tr(gamma+ ...): N1k reads p2 only
  through p2+, equal for k and khat, so N2'(m) = N1k(p2hat), no nested lambda term (gamma = 0).
"""
import os
import sys
from contextlib import redirect_stdout
from io import StringIO

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with redirect_stdout(StringIO()):
    import b62_movingk_check as MK
    import b62_a65_ddim_check as DD

ok = True
# (a)
B = MK.B
for moving in (True, False):
    r1 = MK.residue(B.mapped, False, moving)   # T1V
    r2 = MK.residue(B.hat, False, moving)      # t2' = T0(T1V), single projection at [.quark 2 1]
    a1 = B.ray_series(sp.cancel(r1).subs(MK.eta, 0))
    a2 = B.ray_series(sp.cancel(r2).subs(MK.eta, 0))
    d = [sp.simplify(sp.cancel(a1[j] - a2[j])) for j in range(3)]
    avg = [sp.factor(MK.AC.avg(x)) for x in d]
    tag = 'moving k' if moving else 'fixed k'
    print(f"(a) {tag}: T1V - t2' UV coefficients [u^0, u^1, u^2] = {d}; ray averages = {avg}")
    if moving:
        oka = all(x == 0 for x in d)
        okavg = all(x == 0 for x in avg)
print('(a) 4-d moving k pointwise:', 'PASS' if oka else 'FAIL', '| averaged:', 'PASS' if okavg else 'FAIL')


# (b)
def run(kp, Q7m, lp, Pp, bm, bT, Mq):
    V, dot = DD.V, DD.dot
    L0 = V(kp, bm, *bT)
    p4 = V(lp, 0)
    p2_1 = (-L0[0] - p4[0], -L0[1], (-L0[2][0], -L0[2][1]))
    p2_2 = V(-kp - lp, 0)
    p5, p7, P = V(-lp, Q7m), V(0, Q7m), V(Pp, 0)
    x = (-p2_1[0], p4[0])
    a1 = (-(dot(p2_1, p2_1) - Mq), -dot(p4, p4))
    a2 = (-(dot(p2_2, p2_2) - Mq), -dot(p4, p4))
    n10, n11 = DD.coeffs(DD.N1k(p4, P, p2_1, p5, p7, 1))
    n20, n21 = DD.coeffs(DD.N1k(p4, P, p2_2, p5, p7, 1))
    v1, d1 = DD.h0d(x, a1, n10, n11, 0)
    v2, d2 = DD.h0d(x, a2, n20, n21, 0)
    return sp.factor(sp.simplify(v1 - v2)), sp.factor(sp.simplify(d1 - d2)), (n10 - n20, n11, n21)


import random
random.seed(1)
R = lambda: sp.Rational(random.randint(-9, 9) or 1, random.randint(1, 5))
okb = True
for trial in range(6):
    kp, Q7m, lp, Pp = R(), R(), R(), abs(R())
    if trial == 0:
        kp, Q7m, lp = sp.Rational(4, 5), sp.Rational(-9, 4), sp.Rational(-1, 2)   # part-5 failing point
    for bm, bT in ((0, (0, 0)), (R(), (R(), R()))):
        dv, dd, info = run(kp, Q7m, lp, Pp, bm, bT, 0)
        okb &= dv == 0 and dd == 0
        print(f"(b) k+={kp} Q7m={Q7m} lp={lp} b-={bm} bT={bT}: h0 diff = {dv}, hd diff = {dd}, "
              f"N.c0 diff = {sp.simplify(info[0])}, N1.c1 = {sp.factor(info[1])}")
print('(b) d-dim h0/hd (d symbolic):', 'PASS' if okb else 'FAIL')
print('STEP5A:', 'PASS' if oka and okb else 'FAIL')
