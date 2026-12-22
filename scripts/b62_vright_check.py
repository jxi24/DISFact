#!/usr/bin/env python3
"""B62 stretch 16 step 0: vertexRightQ (R3) numeric check before the Hard/Limit/Product/Scalar/S2 layers.
Run python3 -B scripts/b62_vright_check.py (numpy, SymPy, mpmath), from scripts/ or the repo root.

Lean line map (B62 stretch 15): chain [0,5,7,10,2] (anti [1,3,11,8,6]), cut line 5 (read at half-edge 5),
sideConj false, feynmanDenom false.  Canonical routing (chords 1, 4; h5zz36/37), computed by hand from
`vertexRight` (UVSkeleton.lean): h5 = -l0, h7 = h5 + l1, h10 = -l0 + l1 (+ q), h4 = l1, h2 = -l0 (target).
  vertexLeft  E  = [L10, V2, L7, V4, L5, V1, L2, V3, L0]: t1 hard E[1..5] = V L7 Vb L5 V, outer g+ L2 n;
                  t2' hard E[1..7] = V L7 Vb L5 V L2 n.
  vertexRight E  = [L2, V3, L10, V2, L7, V4, L5, V1, L0]: t1 hard E[3..7] = V L7 Vb L5 V, outer n L10 g+;
                  t2' hard E[1..7] = n L10 V L7 Vb L5 V  (reversed `_rev` shape, cut line 5 last).
Claims checked:
 (A) Lean metric reduction C(2 e a b - 2 b a e + (2-d) a b e) = gamma^mu a b e gamma_mu at d = 4 (4x4 Dirac).
 (B) Scalars (d generic, d-independent trace recursion tr 1 = 4, as lcTr4/6/8), line map
     p7_L := p5_R (cut), p5_L := p7_R, p2_L := p10_R:
     S1_R = tr(H(p7_R,k,p5_R) nbar)/2 * (n.p10_R)   ==  vertexLeftN1k form tr(H(p7_L,k,p5_L) nbar)/2 * (n.p2_L)
     S2_R = tr(n p10 H(p7_R,k,p5_R) nbar)/2         ==  vertexLeft t2' form tr(H(p7_L,k,p5_L) p2 n nbar)/2
     both photon modes, plus the l_T^2 (lsq) strings of antiVertexLeft_hard_T0T1V relabelled.
 (C) Right-side poles: I(s) = int dm 1/((x0 m+B0+i s eta)(x1 m+B1+i s eta)), x0 x1 < 0: I(false) = -I(true)
     (= conj), so the two-pole value only changes by an overall sign.
 (D) Three limits (h5zz70 / hbar, after #194 uvBarInput) for the vertexRight pair in its own routing
     (l1 enters lines 10 and 4 with the same sign; k = p4 = l1): L = 0, A equal for t1, t2', tt (F1-F2) -> 0,
     and F_R = zeta F_L with a constant zeta (overall sign from k -> -k, sideConj and the pole side).
"""
import os
import sys
from contextlib import redirect_stdout
from io import StringIO

import mpmath as mp
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
with redirect_stdout(StringIO()):
    import b62_a65_ddim_check as DD
    import b62_after194_check as A1

rng = np.random.default_rng(20261222)
ok = True


def report(name, good, extra=''):
    global ok
    ok &= bool(good)
    print(f'{name:60s} {"ok" if good else "FAIL"} {extra}')


# ---------- (A) 4x4 Dirac check of the metric reduction ----------
I2, Z2 = np.eye(2), np.zeros((2, 2))
sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])
G = [np.block([[I2, Z2], [Z2, -I2]])] + [np.block([[Z2, s], [-s, Z2]]) for s in (sx, sy, sz)]
eta = np.diag([1., -1, -1, -1])
sl = lambda p: sum(eta[m, m] * p[m] * G[m] for m in range(4))
for _ in range(3):
    a, b, e = (sl(rng.normal(size=4)) for _ in range(3))
    lhs = sum(eta[m, m] * G[m] @ a @ b @ e @ G[m] for m in range(4))
    rhs = 2 * e @ a @ b - 2 * b @ a @ e + (2 - 4) * a @ b @ e
    report('(A) gamma^mu a b e gamma_mu = 2eab - 2bae + (2-d)abe at d=4', np.allclose(lhs, rhs))


# ---------- (B) traces, generic d ----------
def dot(p, q):  # light-cone (plus, minus, t1, t2), as DD.dot
    return p[0]*q[1] + p[1]*q[0] - p[2]*q[2] - p[3]*q[3]


def tr(vs):
    if not vs:
        return 4.0
    return sum((-1)**(j-1) * dot(vs[0], vs[j]) * tr(vs[1:j] + vs[j+1:]) for j in range(1, len(vs)))


def trlin(terms):  # terms: list of (coeff, [vectors])
    return sum(c * tr(v) for c, v in terms)


def H(a, b, e, d, P=None):
    if P is None:
        return [(2, [e, a, b]), (-2, [b, a, e]), (2 - d, [a, b, e])]
    return [(1, [P, a, b, e, P])]


def wrap(terms, pre, post):
    return [(c, pre + v + post) for c, v in terms]


wil, nb = (0., 1., 0., 0.), (1., 0., 0., 0.)
nP, nM = (0., np.sqrt(2), 0., 0.), (1/np.sqrt(2), 0., 0., 0.)
for trial in range(4):
    d = 4 - 2 * rng.normal()
    p5R, p7R, p10R, k, P = (tuple(rng.normal(size=4)) for _ in range(5))
    p7L, p5L, p2L = p5R, p7R, p10R
    for mode in ('metric', 'momenta'):
        PP = None if mode == 'metric' else P
        S1R = trlin(wrap(H(p7R, k, p5R, d, PP), [], [nb])) / 2 * dot(wil, p10R)
        S1L = trlin(wrap(H(p7L, k, p5L, d, PP), [], [nb])) / 2 * dot(wil, p2L)
        S2R = trlin(wrap(H(p7R, k, p5R, d, PP), [wil, p10R], [nb])) / 2
        S2L = trlin(wrap(H(p7L, k, p5L, d, PP), [], [p2L, wil, nb])) / 2
        report(f'(B) {mode:7s} S1_R = S1_L (line map) d={d:.3f}', abs(S1R - S1L) < 1e-9 * (1 + abs(S1L)),
               f'{S1R:+.6e} {S1L:+.6e}')
        report(f'(B) {mode:7s} S2_R = S2_L (line map) d={d:.3f}', abs(S2R - S2L) < 1e-9 * (1 + abs(S2L)),
               f'{S2R:+.6e} {S2L:+.6e}')
    # lsq strings: vertexLeft_hard_T0T1V (traced with nbar) vs the _rev (antiVertexLeft) shape relabelled
    a, c = p7R, p5R            # right inner (p7, ., p5); left inner (p7_L, ., p5_L) = (p5_R, ., p7_R)
    L_lsq = [(2*(d-2), [p5L, p7L, wil]), ((d-2)*(d-4), [p7L, p5L, wil]), (-2, [p5L, p7L, nP, nM, wil]),
             (2, [nP, p7L, p5L, nM, wil]), (d-2, [p7L, nP, p5L, nM, wil]), (-2, [p5L, p7L, nM, nP, wil]),
             (2, [nM, p7L, p5L, nP, wil]), (d-2, [p7L, nM, p5L, nP, wil])]
    R_lsq = [(2*(d-2), [wil, c, a]), ((d-2)*(d-4), [wil, a, c]), (-2, [wil, nP, c, a, nM]),
             (2, [wil, nP, nM, a, c]), (d-2, [wil, nP, a, nM, c]), (-2, [wil, nM, c, a, nP]),
             (2, [wil, nM, nP, a, c]), (d-2, [wil, nM, a, nP, c])]
    tl, trr = trlin(wrap(L_lsq, [], [nb])), trlin(wrap(R_lsq, [], [nb]))
    report(f'(B) lsq strings tr(. nbar): R(_rev, relabelled) = L, d={d:.3f}', abs(tl - trr) < 1e-9 * (1 + abs(tl)),
           f'{trr:+.6e} {tl:+.6e}')

# ---------- (C) pole side ----------
mp.mp.dps = 30
for (x0, x1, B0, B1) in ((0.7, -1.3, 0.4, -2.1), (-2.0, 0.5, 1.1, 0.3)):
    ee = mp.mpf('1e-4')
    Is = {}
    for s in (1, -1):
        f = lambda mm: 1 / ((x0*mm + B0 + 1j*s*ee) * (x1*mm + B1 + 1j*s*ee))
        poles = sorted([-B0/x0, -B1/x1])
        Is[s] = mp.quad(f, [-mp.inf, poles[0] - 1, poles[0], poles[0] + 1, poles[1] - 1, poles[1], poles[1] + 1,
                            mp.inf], maxdegree=10)
    ref = 2j * mp.pi / (x1*B0 - x0*B1)
    report(f'(C) I(true) = +-2 pi i/(x1 B0 - x0 B1), I(false) = -I(true)  x=({x0},{x1})',
           abs(abs(Is[1]) - abs(ref)) < 1e-3 * abs(ref) and abs(Is[-1] + Is[1]) < 1e-3 * abs(ref),
           f'I(t)={mp.nstr(Is[1], 6)} I(f)={mp.nstr(Is[-1], 6)} ref={mp.nstr(ref, 6)}')

# ---------- (D) three limits, vertexRight routing, right poles ----------
v1, v2, m, d = A1.v1, A1.v2, DD.m, DD.d


def N1kR(k, P, p10, p5, p7, sk):
    """vertexRight T1V scalar in Lean order: H(p7_R, k, p5_R) (cut 5 last), outer n.p10; K-gluon sign -1."""
    k = DD.sh(k, sk)
    c = sp.I*DD.Qc*(sp.I*4*sp.pi)*(sp.I*(sp.I*DD.Qc))
    tr4, tr6 = DD.tr4, DD.tr6
    return -(((-DD.ab1)*c*sp.Rational(1, 2)*(2*tr4(p5, p7, k, DD.nb) - 2*tr4(k, p7, p5, DD.nb)
                                            + (2-d)*tr4(p7, k, p5, DD.nb))
              + DD.ab2*c*sp.Rational(1, 2)*tr6(P, p7, k, p5, P, DD.nb))*(sp.I*(sp.I*4*sp.pi)*p10[0]))


def modelR(kp, Q7m, lp, Pp, bm, bT, dval, sigma):
    L0 = DD.V(kp, bm, *bT)
    p4 = (-sp.nsimplify(lp), sp.S(0), (-v1, -v2))          # l1 = -L1 of the vertexLeft frame
    p10 = {1: (-L0[0] + p4[0], -L0[1], (-L0[2][0] - v1, -L0[2][1] - v2)),
           2: (-L0[0] + p4[0], sp.S(0), (-v1, -v2))}
    p5, p7, P = DD.V(0, Q7m), DD.V(-lp, Q7m), DD.V(Pp, 0)   # cut 5; p7 = p5 + l1 (collinear-projected)
    subs = {d: dval, DD.ab1: sp.Rational(3, 7), DD.ab2: sp.Rational(-2, 5), DD.Qc: sp.Rational(2, 3)}
    out = {}
    for t in (1, 2):
        N = sp.expand(N1kR(p4, P, p10[t], p5, p7, -1).subs(subs))
        assert N.coeff(m, 1) == 0 and sp.diff(N, v1) == 0 and sp.diff(N, v2) == 0
        q10, q4 = DD.sh(p10[t], 1), DD.sh(p4, 1)            # l1 minus enters 10 and 4 with slope +1
        D10, D4 = sp.expand(DD.dot(q10, q10)), sp.expand(DD.dot(q4, q4))
        x0, x1 = D10.coeff(m, 1), D4.coeff(m, 1)
        B0, B1 = D10.coeff(m, 0), D4.coeff(m, 0)
        out[t] = (sigma*complex(N), sp.lambdify((v1, v2), x1*B0 - x0*B1, 'mpmath'), float(x0), float(x1),
                  float(x1 - x0))
    return out


mp.mp.dps = 30
pts = [(sp.Rational(4, 5), sp.Rational(-9, 4), sp.Rational(-1, 2), 2, sp.Rational(3, 2), (1, -2)),
       (sp.Rational(5, 2), sp.Rational(5, 3), sp.Rational(-3, 4), 1, sp.Rational(-2, 3), (sp.Rational(1, 2), 3))]
for pt in pts:
    for eps in (mp.mpf(0), mp.mpf('0.3')):
        dv = 4 - 2*sp.nsimplify(str(eps))
        datR, datL = modelR(*pt, dv, -1), A1.model(*pt, dv)
        row = []
        for tt in (mp.mpf(10)**3, mp.mpf(10)**5, mp.mpf(10)**7):
            f1, f2 = A1.F(datR[1], tt, eps), A1.F(datR[2], tt, eps)
            g1 = A1.F(datL[1], tt, eps)
            row.append((tt, f1, tt*f1, tt*f2, tt*(f1 - f2), f1/g1))
        last, mid = row[-1], row[1]
        good = (abs(last[1]) < 0.02*abs(mid[1]) and abs(last[4]) < 0.02*abs(mid[4])
                and abs(last[2] - mid[2]) < 1e-3*abs(last[2]) and abs(last[2] - last[3]) < 1e-3*abs(last[2])
                and all(abs(r[5] - row[0][5]) < 1e-8 for r in row))
        report(f'(D) three limits right poles pt={pt[:3]} eps={eps}', good,
               f'A={mp.nstr(last[2], 8)} tt(F1-F2)={mp.nstr(last[4], 3)} zeta={mp.nstr(row[0][5], 8)}')
print('B62 vright check:', 'PASS' if ok else 'FAIL')
