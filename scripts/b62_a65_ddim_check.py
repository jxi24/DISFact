#!/usr/bin/env python3
"""B62 A6.5 check in d = 4 - 2 eps: the h0, hd hypotheses of `three_limits_twoPoleG` for the data of
`vertexLeft_uvBarInput_T1V_twoPoleG` (t1) and `vertexLeft_uvBarInput_T0T1V_twoPoleG` (t2).
Run python3 -B scripts/b62_a65_ddim_check.py (SymPy).

The Lean traces lcTr4/6/8 are the d-independent recursion (tr 1 = 4); d enters only through the explicit
coefficients of vertexLeftN1k / vertexLeftN2k / vertexLeftN2kLam, kappa = c4 c2/(d-2) and photonSplit. So
d is kept symbolic. Frame (B62, h5zz51/h5zz54, at tt = 0, m = 0, H = hard map):
  L0 = (k+, b-, bT) (hard loop: plus fixed by the cut line 7, minus/perp = pinned bb), L1 = (lp, 0, 0),
  q7 q = (k+, Q7m, 0); p4 = L1 (slope +1); p2 = -L0 - L1 on t1 (slope -1), -(L0hat) - L1 on t2 (hardSub {0});
  p5 = (-lp, Q7m, 0); p7 = (0, Q7m, 0).  x_j = p+ * slope (j = 0: line 2, j = 1: line 4), a_j = -Re sqD_j.
  t1: (alpha, beta, gamma) = (N1.c0, N1.c1, 0);  t2: (N2.c0, N2.c1, -kappa L)/2, kappa = -1/(d-2).
The common factor J A w / p5 and K = (2pi)^-4L cutJac (prod 2x)^-1 2 pi i are equal for t1, t2 (assumed:
cutJac t1 = cutJac t2 at the shared hard map) and dropped.
"""
import random

import sympy as sp

d, ab1, ab2, Qc = sp.symbols('d ab1 ab2 qc')
m = sp.Symbol('m')
r2 = sp.sqrt(2)


def V(p, mi, t1=0, t2=0):
    return (sp.nsimplify(p), sp.nsimplify(mi), (sp.nsimplify(t1), sp.nsimplify(t2)))


def sh(v, s):  # minusShift (m s)
    return (v[0], v[1] + m*s, v[2])


def dot(p, q):
    return p[0]*q[1] + p[1]*q[0] - p[2][0]*q[2][0] - p[2][1]*q[2][1]


def tr4(a, b, c, e):
    return 4*(dot(a, b)*dot(c, e) - dot(a, c)*dot(b, e) + dot(a, e)*dot(b, c))


def tr6(a, b, c, e, f, g):
    return (dot(a, b)*tr4(c, e, f, g) - dot(a, c)*tr4(b, e, f, g) + dot(a, e)*tr4(b, c, f, g)
            - dot(a, f)*tr4(b, c, e, g) + dot(a, g)*tr4(b, c, e, f))


def tr8(a, b, c, e, f, g, h, i):
    return (dot(a, b)*tr6(c, e, f, g, h, i) - dot(a, c)*tr6(b, e, f, g, h, i)
            + dot(a, e)*tr6(b, c, f, g, h, i) - dot(a, f)*tr6(b, c, e, g, h, i)
            + dot(a, g)*tr6(b, c, e, f, h, i) - dot(a, h)*tr6(b, c, e, f, g, i)
            + dot(a, i)*tr6(b, c, e, f, g, h))


I, pi = sp.I, sp.pi
wil, nb, nP, nM = V(0, 1), V(1, 0), (0, r2, (0, 0)), (1/r2, 0, (0, 0))


def N1k(k, P, p2, p5, p7, sk):
    k = sh(k, sk)
    c = I*Qc*(I*4*pi)*(I*(I*Qc))
    return ((-ab1)*c*sp.Rational(1, 2)*(2*tr4(p5, p7, k, nb) - 2*tr4(k, p7, p5, nb)
                                        + (2-d)*tr4(p7, k, p5, nb))
            + ab2*c*sp.Rational(1, 2)*tr6(P, p7, k, p5, P, nb))*(I*(I*4*pi)*p2[0])


def Kc():
    return I*Qc*(I*4*pi)*I*(I*Qc)*I*(I*4*pi)


def N2k0(k, P, p2, p5, p7, sk, s2):
    k, p2 = sh(k, sk), sh(p2, s2)
    K = Kc()
    return ((-ab1)*sp.Rational(1, 2)*K*(2*tr6(p5, p7, k, p2, wil, nb) - 2*tr6(k, p7, p5, p2, wil, nb)
                                         + (2-d)*tr6(p7, k, p5, p2, wil, nb))
            + ab2*sp.Rational(1, 2)*K*tr8(P, p7, k, p5, P, p2, wil, nb))


def N2kLam(P, p5, p7):
    K = Kc()
    return ((-ab1)*sp.Rational(1, 2)*K*(2*(d-2)*tr4(p5, p7, wil, nb) + (d-2)*(d-4)*tr4(p7, p5, wil, nb)
            - 2*tr6(p5, p7, nP, nM, wil, nb) + 2*tr6(nP, p7, p5, nM, wil, nb) + (d-2)*tr6(p7, nP, p5, nM, wil, nb)
            - 2*tr6(p5, p7, nM, nP, wil, nb) + 2*tr6(nM, p7, p5, nP, wil, nb) + (d-2)*tr6(p7, nM, p5, nP, wil, nb))
            + ab2*sp.Rational(1, 2)*K*(2*tr6(P, p7, P, p5, wil, nb) + (d-2)*tr6(P, p7, p5, P, wil, nb)
                                        - tr8(P, p7, nP, p5, P, nM, wil, nb) - tr8(P, p7, nM, p5, P, nP, wil, nb)))


def coeffs(expr):
    e = sp.expand(expr)
    assert sp.degree(e, m) <= 1
    return e.coeff(m, 0), e.coeff(m, 1)


def h0d(x, a, al, be, ga):
    S = [j for j in (0, 1) if x[j] < 0]
    v = sum(x[1-j]*(2*x[j]*ga + be)/(x[1-j]-x[j]) for j in S)
    dv = sum((x[1-j]*(2*x[j]*al + be*a[j])*(x[1-j]-x[j])
              - x[1-j]*(2*x[j]*ga + be)*(a[j]*x[1-j] - a[1-j]*x[j]))/(x[1-j]-x[j])**2 for j in S)
    return v, dv


def run(kp, Q7m, lp, Pp, bm, bT, Mq):
    L0 = V(kp, bm, *bT)
    p4 = V(lp, 0)
    p2_1 = (-L0[0] - p4[0], -L0[1], (-L0[2][0], -L0[2][1]))
    p2_2 = V(-kp - lp, 0)
    p5, p7, P = V(-lp, Q7m), V(0, Q7m), V(Pp, 0)
    x = (-p2_1[0], p4[0])
    a1 = (-(dot(p2_1, p2_1) - Mq), -dot(p4, p4))
    a2 = (-(dot(p2_2, p2_2) - Mq), -dot(p4, p4))
    n10, n11 = coeffs(N1k(p4, P, p2_1, p5, p7, 1))
    n20, n21 = coeffs(N2k0(p4, P, p2_2, p5, p7, 1, -1))
    lam = sp.expand(N2kLam(P, p5, p7))
    kap = -1/(d-2)
    v1, d1 = h0d(x, a1, n10, n11, 0)
    v2, d2 = h0d(x, a2, n20/2, n21/2, -kap*lam/2)
    return sp.factor(sp.simplify(v1 - v2)), sp.factor(sp.simplify(d1 - d2)), (n11, n21, lam, x, a1, a2)


random.seed(1)
R = lambda: sp.Rational(random.randint(-9, 9) or 1, random.randint(1, 5))
allok = True
for trial in range(4):
    kp, Q7m, lp, Pp = R(), R(), R(), abs(R())
    for bm, bT, Mq, tag in ((0, (0, 0), 0, 'collinear L0 (b- = bT = 0)'), (R(), (R(), R()), 0, 'generic bb')):
        dv, dd, info = run(kp, Q7m, lp, Pp, bm, bT, Mq)
        ok = dv == 0 and dd == 0
        allok &= ok
        print(f'k+={kp} Q7m={Q7m} lp={lp} P+={Pp} [{tag}, b-={bm}, bT={bT}]  x={info[3]} a1={info[4]} a2={info[5]}')
        print(f'   h0 diff = {dv}\n   hd diff = {dd}')
        if trial == 0:
            print(f'   N1.c1 = {sp.factor(info[0])}\n   N2.c1 = {sp.factor(info[1])}\n   L = {sp.factor(info[2])}')
print('A6.5 h0/hd (d symbolic):', 'PASS' if allok else 'FAIL')
