"""Orientation check of the UFO vertex conventions (lead, 2026-12-03; NOTES/questions.md Q-UFO).

Tree-level Ward identity for q(p1) qbar(p2) -> g(k1, a) g(k2, b), built from the MadGraph5_aMC@NLO
3.6.0 SM UFO (`models/sm`, SHA-256s in N's `scripts/ufo/mg5-3.6.0-sm.sha256`) read literally:

  V_74 / V_135  [q~, q, g]:  coupling GC_11 = i G,  Lorentz FFV1 = Gamma(3,2,1),  colour T(3,2,1)
  V_36          [g, g, g] :  coupling GC_10 = -G,   Lorentz VVV1,                 colour f(1,2,3)
  VVV1 = P(3,1)*Metric(1,2) - P(3,2)*Metric(1,2) - P(2,1)*Metric(1,3) + P(2,3)*Metric(1,3)
         + P(1,2)*Metric(2,3) - P(1,3)*Metric(2,3)

Gamma(3,2,1) = (gamma^mu3)_{s2 s1}: the first spinor index, which contracts with psibar, belongs to
particle 2 (`q`). So the q~qg rule on a fermion line vbar(p2) ... u(p1) is i G gamma^mu T^a.

The script tests the two readings of P(mu, N): the momentum flowing INTO the vertex or OUT of it.
For a physical eps2 (eps2.k2 = 0), k1_mu M^{mu nu} eps2_nu must vanish. With `--transpose` the quark
colour matrices are replaced by their transposes (quarks read as 3-bar), which must flip the answer.

Usage: python3 -I scripts/oracle/ufo_ward_qqgg.py [--transpose]
"""
import sys

import numpy as np

TRANSPOSE = "--transpose" in sys.argv
rng = np.random.default_rng(1)
g = np.diag([1.0, -1, -1, -1])
I2, Z2 = np.eye(2), np.zeros((2, 2))
sig = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
gam = [np.block([[I2, Z2], [Z2, -I2]]).astype(complex)] + [
    np.block([[Z2, s], [-s, Z2]]).astype(complex) for s in sig
]


def dot(a, b):
    return a @ g @ b


def slash(p):
    return sum(g[m, m] * p[m] * gam[m] for m in range(4))


# SU(3) generators T^a = lambda^a / 2 and f^{abc} = -2i tr([T^a, T^b] T^c)
lam = np.zeros((8, 3, 3), complex)
lam[0][0, 1] = lam[0][1, 0] = 1
lam[1][0, 1], lam[1][1, 0] = -1j, 1j
lam[2][0, 0], lam[2][1, 1] = 1, -1
lam[3][0, 2] = lam[3][2, 0] = 1
lam[4][0, 2], lam[4][2, 0] = -1j, 1j
lam[5][1, 2] = lam[5][2, 1] = 1
lam[6][1, 2], lam[6][2, 1] = -1j, 1j
lam[7] = np.diag([1, 1, -2]) / np.sqrt(3)
T = lam / 2
f = np.array([[[(-2j * np.trace((T[a] @ T[b] - T[b] @ T[a]) @ T[c])).real for c in range(8)]
               for b in range(8)] for a in range(8)])
Tq = np.array([t.T for t in T]) if TRANSPOSE else T  # colour matrix on the quark line


def massless(v3):
    return np.array([np.linalg.norm(v3), *v3])


def two_body(P):
    """Two massless momenta summing to P (isotropic in the rest frame, then boosted)."""
    M = np.sqrt(dot(P, P))
    n = rng.normal(size=3)
    n /= np.linalg.norm(n)
    b = P[1:] / P[0]
    bb = b @ b
    gm = 1 / np.sqrt(1 - bb)

    def boost(q):
        bq = b @ q[1:]
        return np.array([gm * (q[0] + bq), *(q[1:] + ((gm - 1) * bq / bb + gm * q[0]) * b)])

    return boost(np.array([M / 2, *(M / 2 * n)])), boost(np.array([M / 2, *(-M / 2 * n)]))


p1, p2 = massless(rng.normal(size=3)), massless(rng.normal(size=3))
P = p1 + p2
k1, k2 = two_body(P)
u = slash(p1) @ rng.normal(size=4).astype(complex)  # massless: p1-slash u = 0
v = slash(p2) @ rng.normal(size=4).astype(complex)
vbar = v.conj() @ gam[0]
G = 1.0


def ggg(s, P1, P2, P3):
    """-G f(1,2,3) VVV1 with P(mu, N) = s * (momentum flowing into the vertex); upper indices."""
    Q1, Q2, Q3 = s * P1, s * P2, s * P3
    t = np.zeros((4, 4, 4))
    for m1 in range(4):
        for m2 in range(4):
            for m3 in range(4):
                t[m1, m2, m3] = (g[m1, m2] * (Q1[m3] - Q2[m3]) - g[m1, m3] * (Q1[m2] - Q3[m2])
                                 + g[m2, m3] * (Q2[m1] - Q3[m1]))
    return -G * t


def ward(s, eps2):
    e1, e2 = k1, eps2.conj()  # gluon 1 longitudinal
    E1 = sum(g[m, m] * e1[m] * gam[m] for m in range(4))
    E2 = sum(g[m, m] * e2[m] * gam[m] for m in range(4))
    vtx = 1j * G
    S1 = 1j * slash(p1 - k1) / dot(p1 - k1, p1 - k1)
    S2 = 1j * slash(p1 - k2) / dot(p1 - k2, p1 - k2)
    spin_t = vbar @ (vtx * E2) @ S1 @ (vtx * E1) @ u
    spin_u = vbar @ (vtx * E1) @ S2 @ (vtx * E2) @ u
    V = ggg(s, P, -k1, -k2)  # gluon c carries P in; gluons a, b carry k1, k2 out
    J = np.array([vbar @ (vtx * gam[r]) @ u for r in range(4)]) * (-1j / dot(P, P))
    sch = sum(J[r] * g[r, r] * V[r, m, n] * g[m, m] * e1[m] * g[n, n] * e2[n]
              for r in range(4) for m in range(4) for n in range(4))
    worst = 0.0
    for a in range(8):
        for b in range(8):
            col = spin_t * (Tq[b] @ Tq[a]) + spin_u * (Tq[a] @ Tq[b])
            col = col + sch * sum(f[c, a, b] * Tq[c] for c in range(8))
            worst = max(worst, np.abs(col).max())
    return worst


eps2 = np.array([0, *np.cross(k2[1:], rng.normal(size=3))]).astype(complex)
eps2 -= dot(eps2, k2) / dot(k1, k2) * k1
assert abs(dot(eps2, k2)) < 1e-12
print("quark colour matrices:", "T^T (3-bar)" if TRANSPOSE else "T (3)")
for s, name in [(+1, "P(mu,N) flows INTO the vertex"), (-1, "P(mu,N) flows OUT of the vertex")]:
    print(f"  {name:32s} max |k1.M.eps2| = {ward(s, eps2):.3e}")
