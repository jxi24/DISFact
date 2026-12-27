#!/usr/bin/env python3
"""B62 route (Q) zeta de-risk: anti (`vertexLeftQ true f` = antiVertexLeft) vs vertexLeft, Lean chain order.
Run: python3 -B scripts/b62_anti_zeta_check.py (numpy only).

Lean conventions used ([GE.E24f] chainElemsD, rows at the end of the flow):
  vertexLeft chain [0,2,5,7,10]:  E  = [L10, Va, L7, Vb, L5, Vc, L2, Vd, L0]
  anti chain [1,11,8,6,3] (= pair of the reversed one; edges (0,3),(2,6),(5,8),(7,11),(10,1)):
                                  E' = [L3, Vd, L6, Vc, L8, Vb, L11, Va, L1] = reverse(E), lines flipped
  A line is evaluated at the `.quark` half-edge ([GE.E22]): on the anti graph the uncut line at the paired
  half-edge carries -p and -ltCoeff (propMom (pair h) = -propMom h); the cut line (7 / 11) uses the left
  half-edge (B49) and is NOT flipped; target legs (0,10 / 3,1) are fone. Vertices are field-independent:
  Vd = n-slash (K-gluon end at vertex 3), Vb = -k-slash (K-term at 4), Va, Vc = photon (metric gamma^mu ..
  gamma_mu, or momenta mode Pslash .. Pslash).
  t1 = T1V: hard E[1..5] / outer E[0..0] g+ E[6..8]   vs  anti hard E'[3..7] / outer E'[0..2] g+ E'[8..8]
  t2' = T0T1V: hard E[1..7] (outer trivial)           vs  anti hard E'[1..7]
  Scalar of a term: S = tr(X g-/2) * O, Outer = O g+ (the h5zz14 / h5zz16 shape, colour/target dropped).
Claim: S_anti = zeta * S_vertexLeft with zeta = +1 for t1 and for t2'.
"""
import numpy as np

rng = np.random.default_rng(20261222)
I2, Z2 = np.eye(2), np.zeros((2, 2))
sx, sy, sz = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])
G = [np.block([[I2, Z2], [Z2, -I2]])] + [np.block([[Z2, s], [-s, Z2]]) for s in (sx, sy, sz)]
eta = np.diag([1., -1, -1, -1])
gp, gm = (G[0] + G[3]) / np.sqrt(2), (G[0] - G[3]) / np.sqrt(2)


def sl(p):
    return sum(eta[m, m] * p[m] * G[m] for m in range(4))


def hard_metric(elems):
    """sum_mu gamma^mu * prod(elems) * gamma_mu (photon vertices at both ends)."""
    M = np.linalg.multi_dot(elems) if len(elems) > 1 else elems[0]
    return sum(eta[m, m] * G[m] @ M @ G[m] for m in range(4))


def scalar_of(X, Outer):
    O = np.trace(Outer @ gm) / np.trace(gp @ gm)          # Outer = O g+
    assert np.allclose(Outer, O * gp), 'outer not proportional to g+'
    return np.trace(X @ gm / 2) * O


def run(mode):
    p2, p5, p7, k, P, lT = (rng.normal(size=4) for _ in range(6))
    lT[0] = lT[3] = 0                                     # transverse
    c2, c5 = rng.normal(size=2)
    one = np.eye(4)
    nsl = gp
    L = {2: sl(p2) + c2 * sl(lT), 5: sl(p5) + c5 * sl(lT), 7: sl(p7)}   # vertexLeft lines (i/den common)
    Lf = {2: -L[2], 5: -L[5], 7: L[7]}                                  # anti: flipped, cut kept
    Vb = -sl(k)
    if mode == 'metric':
        H = lambda inner: hard_metric(inner)
    else:
        H = lambda inner: sl(P) @ np.linalg.multi_dot(inner) @ sl(P)
    out = {}
    # t1: vertexLeft hard Va L7 Vb L5 Vc ; outer L10 g+ L2 Vd L0
    X = H([L[7], Vb, L[5]]); Outer = one @ gp @ L[2] @ nsl @ one
    # anti: hard E'[3..7] = Vc L8 Vb L11 Va = Vc (-L5) Vb L7 Va ; outer E'[0..2] g+ E'[8] = L3 Vd L6 g+ L1
    Xa = H([Lf[5], Vb, Lf[7]]); Outera = one @ nsl @ Lf[2] @ gp @ one
    out['t1'] = (scalar_of(X, Outer), scalar_of(Xa, Outera))
    # t2': vertexLeft hard E[1..7] = Va L7 Vb L5 Vc L2 Vd ... photon vertices Va, Vc: metric contraction
    # E[1..7] = Va L7 Vb L5 Vc L2 Vd: contract Va with Vc
    if mode == 'metric':
        X2 = sum(eta[m, m] * G[m] @ L[7] @ Vb @ L[5] @ G[m] @ L[2] @ nsl for m in range(4))
        X2a = sum(eta[m, m] * nsl @ Lf[2] @ G[m] @ Lf[5] @ Vb @ Lf[7] @ G[m] for m in range(4))
    else:
        X2 = sl(P) @ L[7] @ Vb @ L[5] @ sl(P) @ L[2] @ nsl
        X2a = nsl @ Lf[2] @ sl(P) @ Lf[5] @ Vb @ Lf[7] @ sl(P)
    out['t2p'] = (scalar_of(X2, gp), scalar_of(X2a, gp))
    return out


if __name__ == '__main__':
    ok = True
    for mode in ('metric', 'momenta'):
        for trial in range(5):
            for t, (s, sa) in run(mode).items():
                z = sa / s
                good = abs(z - 1) < 1e-10
                ok &= good
                print(f'{mode:8s} {t:4s} S_vL={s.real:+.6e}{s.imag:+.1e}i  S_anti={sa.real:+.6e}  zeta={z.real:+.12f}  {"ok" if good else "FAIL"}')
    print('PASS: zeta = +1 for t1 and t2prime' if ok else 'FAIL')
