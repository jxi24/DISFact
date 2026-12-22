#!/usr/bin/env python3
"""B67 "E.h2 h2n plan", Step 1 of S9/S8: can h2n's form `sum -> sum_f c f Q * V_f^{F1}(Q)` hold for F2?

Lean conventions ([GE.E23b] `photonSplit`, [GE.E26'] `multiChainAmpD`):
  value_i(d) = -a_i(d) * Metric + b_i(d) * Momenta,
  F1: (a, b) = (1/(d-2), 1/((d-2) Pt2)),  F2: (a, b) = (Pq/((d-2)Pt2), Pq(d-1)/((d-2)Pt2^2)),
  Pq = P.q, Pt2 = P.P + Pq^2/Q^2, P = projectorP, q = photonMom ([GE.3a]).
In the cat's-ears tree T_G (ct graphs, h2i10/h2i11) Metric and Momenta are d-independent (tree chains,
photon index over four dimensions, Q-B60-4q (b)); d = 4 - 2 eps.
The ct part is delta(eps) T(eps), delta = -A/eps + O(1); the pair limit (h2l3) is -A T'(0) + ..., so what
matters is T_i'(0) in terms of T_F1(0).
Checks:
 (1) T_F1'(0) = T_F1(0) and T_F2'(0) = (Pq/Pt2) T_F1(0) symbolically (the (d-1) of h2n8 drops out of the slope:
     (d-1)/(d-2) = 1 + 1/(d-2)).
 (2) T_F2(0) is NOT (Pq/Pt2) T_F1(0) (so the F2 limit is a multiple of the F1 tree, not of the F2 tree).
 (3) c_F2(Q) = Pq/Pt2 is bounded in Q (-> 2x) for both projectorP choices (leadingPower true / false).
"""
import sympy as sp

eps, M, N, Pq, Pt2 = sp.symbols('epsilon Metric Momenta Pq Pt2')
d = 4 - 2 * eps


def T(i):
    if i == 'F1':
        a, b = 1 / (d - 2), 1 / ((d - 2) * Pt2)
    else:
        a, b = Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2)
    return -a * M + b * N


T1, T2 = T('F1'), T('F2')
s1 = sp.simplify(sp.diff(T1, eps).subs(eps, 0) - T1.subs(eps, 0))
s2 = sp.simplify(sp.diff(T2, eps).subs(eps, 0) - Pq / Pt2 * T1.subs(eps, 0))
s3 = sp.simplify(T2.subs(eps, 0) - Pq / Pt2 * T1.subs(eps, 0))
s4 = sp.simplify((1 - eps) * T1 - T1.subs(eps, 0))
print("(1) T_F1'(0) - T_F1(0) =", s1, "| (1-eps)T_F1 const:", s4 == 0)
print("(1) T_F2'(0) - (Pq/Pt2) T_F1(0) =", s2)
print("(2) T_F2(0) - (Pq/Pt2) T_F1(0) =", s3, "(nonzero: F2 tree not the multiple)")
assert s1 == 0 and s2 == 0 and s3 != 0 and s4 == 0

# (3) boundedness of Pq/Pt2 with Lean kinematics
import math


def ratio(Pplus, m, x, Q, leading):
    xN = 2 * x / (1 + math.sqrt(1 + 4 * x * x * m * m / (Q * Q)))
    mq = 0.0 if leading else m
    xNq = 2 * x / (1 + math.sqrt(1 + 4 * x * x * mq * mq / (Q * Q)))
    q = (-xNq * Pplus, Q * Q / (2 * xNq * Pplus))  # (plus, minus), perp 0
    P = (Pplus, 0.0) if leading else (Pplus, m * m / (2 * Pplus))
    dot = lambda a, b: a[0] * b[1] + a[1] * b[0]
    pq = dot(P, q)
    pt2 = dot(P, P) + pq * pq / (Q * Q)
    return pq / pt2


for leading in (True, False):
    for x in (0.01, 0.3, 0.9):
        vals = [ratio(1.7, 0.94, x, Q, leading) for Q in (1.0, 3.0, 10.0, 100.0, 1e4)]
        print(f"(3) leading={leading} x={x}: Pq/Pt2 =", ", ".join(f"{v:.6f}" for v in vals), "-> 2x =", 2 * x)
        assert abs(vals[-1] - 2 * x) < 1e-6 and max(abs(v) for v in vals) < 2.5
print("ALL CHECKS PASS")
