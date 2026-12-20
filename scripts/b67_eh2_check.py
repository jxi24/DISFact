#!/usr/bin/env python3
"""B67 E.h2j progress 6 (check): d-dependence of the tree value T_G(eps) of the cat's-ears
counterterm graphs and the sum over the 10 families.  Model of [GE.E26b]/[GE.E24t] with
Q-B60-4q (b): cross-chain photon index summed over 4 dims, d only in photonSplit [GE.E23b].
Tree terms: dir = 0, lsq = 0, so no lT atoms and sqD = p^2 (4-d).  Rules: [GE.E22] quark line
i p/(p^2+i eta) (conj. right of cut), [GE.E24i] ctQuark +i p (conj. right), ctCurrent +i Q_f x photon
atom (as current), cut numerator p on shell.  Counterterm coefficient factored out (ct = 1)."""
import numpy as np
rng = np.random.default_rng(1)
I2 = np.eye(2); Z = np.zeros((2, 2))
sx = np.array([[0, 1], [1, 0]]); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1])
g = [np.block([[I2, Z], [Z, -I2]]).astype(complex)] + [np.block([[Z, s], [-s, Z]]) for s in (sx, sy, sz)]
eta = np.diag([1., -1, -1, -1])
def sl(p): return sum(eta[m, m] * p[m] * g[m] for m in range(4))
def dot(a, b): return a @ eta @ b
P = np.array([3.0, 0.2, -0.1, 2.9]); q = np.array([0.5, 0.3, 0.1, -4.0]); Q2 = -dot(q, q)
Pq = dot(P, q); Pt2 = dot(P, P) + Pq**2 / Q2
def split(d, F):
    if F == 'F1': return 1 / (d - 2), 1 / ((d - 2) * Pt2)
    return Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2**2)
Tamp = rng.normal(size=(4,) * 4) + 1j * rng.normal(size=(4,) * 4)   # target T.amp
k1 = rng.normal(size=4); k1p = rng.normal(size=4)                 # off-shell target legs at v1
k2 = rng.normal(size=4); k2p = rng.normal(size=4)                 # at v2
etaR = 1e-12
def prop(k, left):
    s = 1j if left else -1j
    return s * sl(k) / (dot(k, k) + (1j if left else -1j) * etaR)
def ctq(k, left): return (1j if left else -1j) * sl(k)
def vtx(left, atom): return (1j if left else -1j) * atom          # Q_f = 1
# chain matrices (rows at the end of the flow); `ins` = factor inserted on the in/out leg
def chain(left, atom, fam):
    V = vtx(left, atom)
    if fam == 'plain' or fam == 'cur': return V
    if fam == 'qin': k = k1 if left else k2; return V @ prop(k, left) @ ctq(k, left)
    if fam == 'qout': k = k1p if left else k2p; return ctq(k, left) @ prop(k, left) @ V
    if fam == 'cut':   # cut line next to the insertion: on-shell numerator times ctQuark
        k = np.array([1.0, 0.3, 0.4, np.sqrt(1 - 0.25)]); return V @ sl(k) @ ctq(k, not left)
def amp(M1, M2): return np.einsum('abcd,ab,cd->', Tamp, M1, M2)
def TG(d, F, fam, side):
    a, b = split(d, F)
    f1 = fam if side == 'L' else 'plain'; f2 = fam if side == 'R' else 'plain'
    met = sum(eta[r, r] * amp(chain(True, g[r], f1), chain(False, g[r], f2)) for r in range(4))
    mom = amp(chain(True, sl(P), f1), chain(False, sl(P), f2))
    return -a * met + b * mom
fams = [(f, s) for s in 'LR' for f in ('cur', 'qin', 'qout')] + [('cut', s) for s in 'LR' for _ in (0, 1)]
for F in ('F1', 'F2'):
    print(F)
    T0 = {d: TG(d, F, 'plain', 'L') for d in (4.0, 3.6, 3.0)}
    for fam, s in fams:
        vals = [TG(d, F, fam, s) for d in (4.0, 3.6, 3.0)]
        ratio = [v / T0[d] for v, d in zip(vals, (4.0, 3.6, 3.0))]
        print(f"  {fam:4s}{s}: T/T0 = {np.round(ratio, 6)}  (d-2)T = {np.round([v*(d-2) for v,d in zip(vals,(4.,3.6,3.))], 4)}")
    tot = [sum(TG(d, F, fam, s) for fam, s in fams) for d in (4.0, 3.6, 3.0)]
    print("  sum_i T_i / T0:", np.round([t / T0[d] for t, d in zip(tot, (4.0, 3.6, 3.0))], 6))
    e = 1e-6; d0 = 4.0; Tp = (sum(TG(d0 - 2*e, F, f, s) for f, s in fams) - tot[0]) / e
    print("  sum T_i'(0) / sum T_i(0) =", np.round(Tp / tot[0], 5))
    a, b = split(4.0, F)
    print("  momenta-part share of T0 at d=4:", np.round(b * amp(chain(True, sl(P), 'plain'), chain(False, sl(P), 'plain')) / T0[4.0], 5))
