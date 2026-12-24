#!/usr/bin/env python3
"""B62 "After #194" numeric check: the three h5zz70 / hbar limits for the vertexLeft pair with the NEW
[GE.E30a] uvBarInput (B87, PR #194): F(tt) = Shell(0) - eps int_0^1 s^(-1-eps) (Shell(s) - Shell(0)) ds,
Shell(s) = phi-average of the eta -> 0 residue value at lsq = -tt s, v = sqrt(tt (1-s)) (cos phi, sin phi).
Run python3 -B scripts/b62_after194_check.py (SymPy + mpmath), from scripts/ or the repo root.

Frame of b62_a65_ddim_check.py / b62_step5_t2_check.py (B62 h5zz51/h5zz54), now with the free loop
L1 = (lp, m, v) and |l_reg|^2 = tt s (extra = true; |v|^2 + |l_reg|^2 = tt):
  p4 = L1 (slope +1); p2 = -L0 - L1 on t1 = T1V, -(L0hat) - L1 on t2' = T0(T1V) (L0hat = (k+, 0, 0));
  p5 = (-lp, Q7m, 0), p7 = (0, Q7m, 0) (loop 1 collinear-projected on lines 5, 7: no v); K-gluon k = p4(m).
  Denominators sqD_j = p_j^2 - c_j^2 tt s; both t1 and t2' use N1k(k, P, p2, p5, p7) (step5 (b)).
  The common factors (J A w / p5, cutJac, (2pi)^-4L, 2 pi i) are v-independent here and dropped.
Residue (n1 = N.coeff m = 0, x0 x1 < 0): value = N / (x1 B0 - x0 B1), D_j = x_j m + B_j.
Expected (analytic): N1k does not read k_T (all other trace vectors have zero transverse part), so the
cross term -2 bT.v of t1's line 2 only enters at O(1/tt^2) after the phi-average: L = 0 and
A = lim tt F agree for t1, t2', and tt (F1 - F2) = O(1/tt) -> 0, at d = 4 and general d.
"""
import os
import sys
from contextlib import redirect_stdout
from io import StringIO

import mpmath as mp
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with redirect_stdout(StringIO()):
    import b62_a65_ddim_check as DD

mp.mp.dps = 40
v1, v2 = sp.symbols('v1 v2', real=True)
m, d = DD.m, DD.d


def model(kp, Q7m, lp, Pp, bm, bT, dval):
    L0 = DD.V(kp, bm, *bT)
    p4 = (sp.nsimplify(lp), sp.S(0), (v1, v2))
    p2 = {1: (-L0[0] - p4[0], -L0[1], (-L0[2][0] - v1, -L0[2][1] - v2)),
          2: (-L0[0] - p4[0], sp.S(0), (-v1, -v2))}
    p5, p7, P = DD.V(-lp, Q7m), DD.V(0, Q7m), DD.V(Pp, 0)
    subs = {d: dval, DD.ab1: sp.Rational(3, 7), DD.ab2: sp.Rational(-2, 5), DD.Qc: sp.Rational(2, 3)}
    out = {}
    for t in (1, 2):
        N = sp.expand(DD.N1k(p4, P, p2[t], p5, p7, 1).subs(subs))
        assert N.coeff(m, 1) == 0, 'beta != 0'
        assert sp.diff(N, v1) == 0 and sp.diff(N, v2) == 0, 'N reads v'
        q2 = DD.sh(p2[t], -1)          # line 2 minus component moves with -m
        q4 = DD.sh(p4, 1)
        D2 = sp.expand(DD.dot(q2, q2))  # + (-tt s) added below
        D4 = sp.expand(DD.dot(q4, q4))
        x0, x1 = D2.coeff(m, 1), D4.coeff(m, 1)
        B0, B1 = D2.coeff(m, 0), D4.coeff(m, 0)
        out[t] = (complex(N), sp.lambdify((v1, v2), x1*B0 - x0*B1, 'mpmath'), float(x0), float(x1), float(x1 - x0))
    return out


def F(dat, tt, eps):
    N, den, x0, x1, dx = dat
    assert x0 * x1 < 0
    shift = mp.mpf(dx) * (-tt)       # -tt s - tt(1-s) from |v|^2 + l_reg^2 = tt, coefficient (x1 - x0)

    def shell(s):
        r = mp.sqrt(tt * (1 - s))
        return mp.quad(lambda ph: N / (den(r*mp.cos(ph), r*mp.sin(ph)) + shift * s), [0, mp.pi, 2*mp.pi]) / (2*mp.pi)
    s0 = shell(0)
    if eps == 0:
        return s0
    return s0 - eps * mp.quad(lambda s: s**(-1-eps) * (shell(s) - s0), [0, 0.5, 1])


if __name__ == '__main__':
    pts = [(sp.Rational(4, 5), sp.Rational(-9, 4), sp.Rational(-1, 2), 2, sp.Rational(3, 2), (1, -2)),
           (sp.Rational(5, 2), sp.Rational(5, 3), sp.Rational(-3, 4), 1, sp.Rational(-2, 3), (sp.Rational(1, 2), 3))]
    ok = True
    for pt in pts:
        for eps in (mp.mpf(0), mp.mpf('0.3'), mp.mpf('-0.2')):
            dat = model(*pt, 4 - 2*sp.nsimplify(str(eps)))
            row = []
            for tt in (mp.mpf(10)**3, mp.mpf(10)**5, mp.mpf(10)**7):
                f1, f2 = F(dat[1], tt, eps), F(dat[2], tt, eps)
                row.append((tt, f1, tt*f1, tt*f2, tt*(f1 - f2)))
            last = row[-1]
            mid = row[1]
            okp = (abs(last[1]) < 0.02 * abs(mid[1]) and abs(last[4]) < 0.02 * abs(mid[4])
                   and abs(last[2] - mid[2]) < 1e-3 * abs(last[2]) and abs(last[2] - last[3]) < 1e-3 * abs(last[2]))
            ok &= okp
            print(f'pt={pt[:3]} bT={pt[5]} eps={eps}:')
            for tt, f1, a1, a2, dd in row:
                print(f'   tt={mp.nstr(tt, 3)}  F1={mp.nstr(f1, 6)}  tt*F1={mp.nstr(a1, 10)}  tt*F2={mp.nstr(a2, 10)}'
                      f'  tt*(F1-F2)={mp.nstr(dd, 4)}')
    print('AFTER194 three limits (L = 0, A equal, tt(F1-F2) -> 0):', 'PASS' if ok else 'FAIL')
