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

# ---- B67 "E.h2 h2k/h2l" (2026-12-20): per-UV-subgraph residue identity, Lean normalizations ----
# Ordinary UV pole of the one-loop vertex (photon atom gamma^mu, Q_f = 1) and quark self-energy in
# covariant gauge, with the Lean rules: g_s = 4 pi (Q-D6), quark-gluon vertex +i g_s gamma^a t^a,
# quark line i p/(p^2), gluon -i (g - (1 - xi) l l / l^2)/l^2, (2 pi)^-4 per loop, C_F = 4/3; all
# conjugated right of the cut.  Pole of a log-divergent int d^4l f:  i pi^2 <c>/eps (left; Wick
# l0 = i l4, d^4l = i d^4l_E, int dl/l <-> 1/(2 eps)), c = L^4 f(L lhat) averaged over S^3
# (D4 roots = spherical 5-design, exact for the degree <= 4 coefficient), L large.
# Counterterm side: ct = delta(eps) x (ct rule), delta = msbarDelta2 = -xi C_F S_eps/eps, residue
# -xi C_F.  Identity (h2l): ordinary residue X = xi C_F x (ct rule), i.e. ordinary + ct pole = 0.
import itertools
CF = 4 / 3; gs = 4 * np.pi
roots = []
for i, j in itertools.combinations(range(4), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = np.zeros(4); v[i] = si; v[j] = sj; roots.append(v / np.sqrt(2))
def mink(lE): return np.array([1j * lE[3], lE[0], lE[1], lE[2]])   # l0 = i l4_E
def slc(p): return sum(eta[m, m] * p[m] * g[m] for m in range(4))
def dotc(a, b): return a @ eta @ b
def gluon(l, xi, a, b, left):
    s = -1j if left else 1j
    return s * (eta[a, b] - (1 - xi) * (eta[a, a] * l[a]) * (eta[b, b] * l[b]) / dotc(l, l)) / dotc(l, l)
def qprop(p, left): return (1j if left else -1j) * slc(p) / dotc(p, p)
def pole(integrand, left, L=1e4):
    c = sum(L**4 * integrand(L * mink(r)) for r in roots) / len(roots)
    return (1j if left else -1j) * np.pi**2 * c / (2 * np.pi)**4
def selfE(p, xi, left):
    gv = 1j * gs if left else -1j * gs
    def f(l):
        S = qprop(p - l, left)
        return CF * sum(gv * g[a] @ S @ (gv * g[b]) * gluon(l, xi, a, b, left)
                        for a in range(4) for b in range(4))
    return pole(f, left)
def vertex(k, kp, mu, xi, left):
    gv = 1j * gs if left else -1j * gs
    def f(l):
        return CF * sum(gv * g[a] @ qprop(kp - l, left) @ vtx(left, g[mu]) @ qprop(k - l, left) @ (gv * g[b])
                        * gluon(l, xi, a, b, left) for a in range(4) for b in range(4))
    return pole(f, left)
print("h2l residue identity per UV subgraph (max |ordinary residue - xi C_F x ct rule|, scale ~ 1-10):")
for xi in (1.0, 0.3, 2.5):
    for left in (True, False):
        eS = max(np.abs(selfE(k, xi, left) - xi * CF * ctq(k, left)).max() for k in (k1, k2p))
        eV = max(np.abs(vertex(k1, k1p, mu, xi, left) - xi * CF * vtx(left, g[mu])).max() for mu in range(4))
        print(f"  xi={xi} {'L' if left else 'R'}: self-energy (N4 <-> ctQuark FG) {eS:.2e}, "
              f"vertex (N1 <-> ctCurrent) {eV:.2e}")
kc = np.array([1.0, 0.3, 0.4, np.sqrt(0.75)])
print("  cut side (N4 cut <-> ctQuark Cut): |kc-slash X_S(kc)| =",
      f"{np.abs(slc(kc) @ selfE(kc, 1.0, False)).max():.2e} (both families 0, on-shell k k = 0)")
print("  scale: |X_S(k1)| =", f"{np.abs(selfE(k1, 1.0, True)).max():.3f}", " |X_V| =",
      f"{np.abs(vertex(k1, k1p, 1, 1.0, True)).max():.3f}", " (nonzero; a sign flip would give ~2x these)")
