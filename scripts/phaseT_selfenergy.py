#!/usr/bin/env python3
"""Phase-T check of the one-loop quark self-energy pole against the vertex (R.15a.3, B38, 2026-12-08).

Same method and normalization as scripts/phaseT_vertex.py (2 pi i and couplings stripped, Feynman
gauge, massless): numerator g^a X-slash g_a = -(d-2) X-slash, X = p - l, with the full off-shell
numerator X-slash = X_on-slash + gamma+ D_X/(2X+) (B40).  l- by residues (0 < l+ < p+: lone gluon
pole; otherwise 0); the inst term has one denominator, constant in l_T, so it never reaches the
lambda^-2 coefficient.  Integrated over l+ the coefficient should be S(d) = c(d) p-slash with
c(4) = -1/2, so that at eps = 0 the vertex 1/2 gamma^mu (phaseT_vertex.py) equals -dS/dp_mu
(Ward identity Z1 = Z2 for the UV poles).
Run: python3 -I scripts/phaseT_selfenergy.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from phaseT_vertex import (Ser, lam, svar, angular_average, gauss_legendre, slash_vec, mat_mul)

def uv_selfenergy(lp, kin, d):
    pp, pm, kap = kin['pp'], kin['pm'], kin['kap']
    n = d - 2
    TOP = 3
    L = lam(TOP + 8); S = svar(TOP + 8)
    def C(x): return Ser.const(x, TOP + 8)
    if not (0 < lp < pp):
        return {}
    xp = pp - lp
    xT2 = C(kap * kap) - L * S * (2 * kap) + L * L
    pg = L * L * (1 / (2 * lp))
    p1 = C(pm) - xT2 * (1 / (2 * xp))
    cg, c1 = 2 * lp, -2 * xp
    J2 = -(C(Fr(1) / cg) * ((pg - p1) * c1).inv())
    xminus = xT2 * (1 / (2 * xp))
    Xon = [(C(xp), ('c', (1, 0, 0, 0))), (xminus, ('c', (0, 1, 0, 0))),
           (C(kap), ('c', (0, 0, 1, 0))), (-L, ('W',))]
    total = {}
    for coef, letter in Xon:
        ser = J2 * coef * (-(d - 2))
        for spow, val in ser.d.get(2, {}).items():
            for k, v in angular_average(spow, (letter,), n, (1, 0)).items():
                total[k] = total.get(k, 0) + val * v
    return {k: v for k, v in total.items() if v != 0}

def integrated(kin, d, nq=32):
    xs, ws = gauss_legendre(nq)
    tot = {}
    lo, hi = Fr(0), kin['pp']
    for x, w in zip(xs, ws):
        lp = lo + (hi - lo) * Fr((1 + x) / 2)
        for k, v in uv_selfenergy(lp, kin, d).items():
            tot[k] = tot.get(k, 0.0) + float(v) * w * float(hi - lo) / 2
    return tot

if __name__ == '__main__':
    kins = [dict(pp=Fr(2), pm=Fr(-1), kap=Fr(0)), dict(pp=Fr(1), pm=Fr(-3, 5), kap=Fr(1, 2)),
            dict(pp=Fr(3, 2), pm=Fr(7, 4), kap=Fr(2))]
    for kin in kins:
        for eps in [Fr(0), Fr(1, 10)]:
            A = integrated(kin, 4 - 2 * eps)
            P = slash_vec(kin['pp'], kin['pm'], kin['kap'], 0)
            k0 = max(P, key=lambda k: abs(P[k]))
            c = A.get(k0, 0.0) / float(P[k0])
            res = max(abs(A.get(k, 0.0) - c * float(P.get(k, 0))) for k in set(A) | set(P))
            print(f"p=({kin['pp']},{kin['pm']},{kin['kap']}) eps={eps}: S = c p-slash, c = {c:.12f},"
                  f" residual {res:.1e}")
