#!/usr/bin/env python3
"""B21 (A) task (e): per-sum-of-cuts check of the one-loop remainder at the mapped points
(region-terms agent, 2026-12-05).  Pure Python + numpy, < 2 s.  Run: python3 -I scripts/b21_cuts_check.py

Forward graph G: target T, quark line T -k-> a -(k-l)-> g1 -(K-l)-> b -(K)-> g2 -k-> T, gluon a-b (l),
K = k + q, photon vertices g1, g2 (one orientation, g1 left).  Shared routing (B25): target loop k,
gluon loop l; FwdLoop coordinates (k+, k_T, l+, l_T).  Feynman gauge (-g on every gluon, cut or
not, as in [GE.E23a]), photon indices contracted with -g_{mu nu}, model blob Phi(k) = gamma^- phi(k),
phi = exp(-|k^2|/M^2) (T_H Phi = Phi under the quark pair projection).
Cuts of G (this orientation) that are DIS cuts:
  V (left {a, g1, b}; cut line b-g2):  regions R_c = {T, a} and R_H = {T};
  R (left {a, g1}; cut lines g1-b, a-b): only R_H = {T}.  {T, a} fails `attach_not_cut` (Q-D3:
    the gluon a-b is an A-H line and is cut), {T, a, b} leaves H = {g1, g2} disconnected.
Mapped points (B24 (a), [GE.E14m], hardPlus = target loop [RG.11.d13]):
  Gamma_V: blob at (k+, k-_V, k_T), (k+q)^2 = 0;  factor pi/K+.
  Gamma_R: blob at (k+, k-_R, k_T), (k+q-l)^2 = 0, l^2 = 0;  factor pi/(K+ - l+) pi/l+.
  V region terms: hard parts in phase C (k-hat+ = -q+), blob at (-q+, k-_V, k_T), factor
    pi/q- |dk-_V/dk+|: exactly B21's kinematics, so its verified closed forms apply.
  T_H Gamma_R: k-hat+ = -q+ + l+ + l_T^2/(2(q- - l-)), l exact, blob at (k-hat+, k-_R, k_T),
    factor pi/(q- - l-) pi/l+ |dk-_R/dk+|.
Checks, at fixed (k+, k_T) with 0 < K+ and 0 < l+ < K+ (where both cuts live), as l_T -> 0:
 1. l_T^2 T_H Gamma_R tends to a nonzero constant: the Feynman-gauge initial-state collinear
    singularity of the interference graph, (k-hat - l)^2 = -k-hat+ l_T^2/l+, is not removed;
 2. Gamma_R and Gamma_V (exact l- integral by residues, symmetric arc) stay bounded;
 3. the V region terms stay bounded: T_H(1 - C_c) Gamma_V = A/(l_T^2+D) + B/(l_T^2(l_T^2+D)) - (B/D)/l_T^2
    (B21 parts 1-2) and C_c Gamma_V = -((1-x)/x)/((l_T - x k_T)^2 + x(1-x)|k^2|) (B21 part 4).
So sum over the cuts of the remainder ~ +T_H Gamma_R ~ c/l_T^2 near l_T = 0 for every 0 < l+ < K+:
int d^2 l_T diverges like 2 pi c log(1/l_T,min).  The mirror orientation is the complex conjugate
and adds, it does not cancel.  Relative normalization of the terms is irrelevant: only one term is
singular.
"""
import math
import numpy as np

I2 = np.eye(2); sx = np.array([[0, 1], [1, 0]]); sy = np.array([[0, -1j], [1j, 0]])
sz = np.array([[1, 0], [0, -1]]); Z2 = np.zeros((2, 2))
G = [np.block([[I2, Z2], [Z2, -I2]]).astype(complex)] + \
    [np.block([[Z2, s], [-s, Z2]]).astype(complex) for s in (sx, sy, sz)]
ETA = [1, -1, -1, -1]


def slash(v):                      # light-cone (v+, v-, v1, v2), metric (+,-,-,-)
    p, m, a, b = v
    c = ((p + m) / math.sqrt(2), a, b, (p - m) / math.sqrt(2))
    return sum(ETA[mu] * c[mu] * G[mu] for mu in range(4))


def dot(v, w): return v[0] * w[1] + v[1] * w[0] - v[2] * w[2] - v[3] * w[3]
def add(*vs): return tuple(sum(x) for x in zip(*vs))
def neg(v): return tuple(-x for x in v)


GM = slash((1, 0, 0, 0))           # gamma^-
xB, Q2, M2 = 0.3, 10.0, 1.0
qp, qm = -xB, Q2 / (2 * xB)
q = (qp, qm, 0.0, 0.0)
kp, kT = 0.31, 0.3                  # blob coordinate; K+ = k+ + q+ = 0.01
Kp = kp + qp


def phi(k): return math.exp(-abs(dot(k, k)) / M2)


def chain(k, K, l):
    """Tr[gamma^- g^nu K g_a (K-l) g_nu (k-l) g^a] contracted with -g_{nu nu'} and -g_{a a'}."""
    tot = 0
    for n in range(4):
        for a in range(4):
            tot += ETA[n] * ETA[a] * np.trace(GM @ G[n] @ slash(K) @ G[a] @ slash(add(K, neg(l)))
                                              @ G[n] @ slash(add(k, neg(l))) @ G[a])
    return -tot


def kV(): return (kp, kT ** 2 / (2 * Kp) - qm, kT, 0.0)


def kR(l):
    lp, lm, lx, ly = l
    return (kp, lm + ((kT - lx) ** 2 + ly ** 2) / (2 * (Kp - lp)) - qm, kT, 0.0)


def gamma_R(lp, lT):
    l = (lp, lT ** 2 / (2 * lp), lT, 0.0); k = kR(l); K = add(k, q)
    return (math.pi / (Kp - lp) * math.pi / lp * phi(k) * chain(k, K, l)
            / (dot(add(k, neg(l)), add(k, neg(l))) * dot(K, K)))


def TH_gamma_R(lp, lT):
    l = (lp, lT ** 2 / (2 * lp), lT, 0.0); k = kR(l)
    kh = (-qp + lp + lT ** 2 / (2 * (qm - l[1])), 0.0, 0.0, 0.0); Kh = add(kh, q)
    jac = (kT - lT) ** 2 / (2 * (Kp - lp) ** 2)
    return (math.pi / (qm - l[1]) * math.pi / lp * jac * phi((kh[0], k[1], kT, 0.0))
            * chain(kh, Kh, l) / (dot(add(kh, neg(l)), add(kh, neg(l))) * dot(Kh, Kh)))


def lminus_int(N, dens):
    """int dl- N/prod D_i, D_i = 2 p+ (c + s l-) - pT2 + i0: upper-half-plane residues, symmetric arc."""
    def D(i, z):
        pp, c, s, pT2 = dens[i]; return 2 * pp * (c + s * z) - pT2
    tot = 0
    for i, (pp, c, s, pT2) in enumerate(dens):
        if pp * s < 0:
            z = (pT2 / (2 * pp) - c) / s
            r = N(z) / (2 * pp * s)
            for j in range(len(dens)):
                if j != i: r /= D(j, z)
            tot += 2j * math.pi * r
    Zb = 1e7; cinf = Zb * N(Zb)
    for j in range(len(dens)): cinf /= D(j, Zb)
    return tot - 1j * math.pi * cinf


def gamma_V(lp, lT):
    k = kV(); K = add(k, q)
    dens = [(lp, 0.0, 1, lT ** 2), (k[0] - lp, k[1], -1, (kT - lT) ** 2),
            (K[0] - lp, K[1], -1, (kT - lT) ** 2)]
    return math.pi / Kp * phi(k) * lminus_int(lambda z: chain(k, K, (lp, z, lT, 0.0)), dens)


def V_region_terms(lp, lT):
    """B21's closed forms at the mapped V point (phase C, k-hat+ = -q+), common factor dropped."""
    x = lp / (-qp); D = x * (1 - x) * Q2; A = x - 1; B = -Q2 * (1 - x) ** 2
    kmap = (-qp, kV()[1], kT, 0.0); k2 = abs(dot(kmap, kmap))
    th = A / (lT ** 2 + D) + B / (lT ** 2 * (lT ** 2 + D)) - (B / D) / lT ** 2
    cc = -((1 - x) / x) / ((lT - x * kT) ** 2 + x * (1 - x) * k2)
    return th, cc


print("K+ = %.3g, k^2 at the V solve = %.4g" % (Kp, dot(kV(), kV())))
for lp in (0.008, 0.005, 0.002):
    print("l+ = %.3f:" % lp)
    for lT in (1e-1, 1e-2, 1e-3, 1e-4):
        a = TH_gamma_R(lp, lT); b = gamma_R(lp, lT); c = gamma_V(lp, lT); th, cc = V_region_terms(lp, lT)
        print("  l_T=%.0e  l_T^2 T_H Gamma_R=%+.5e  |Gamma_R|=%.4e  |Gamma_V|=%.4e  T_H(1-C_c)V=%+.4e  C_c V=%+.4e"
              % (lT, (lT ** 2 * a).real, abs(b), abs(c), th, cc))
print("=> l_T^2 T_H Gamma_R -> const != 0, every other term bounded: the summed remainder is not")
print("   integrable at l_T -> 0 for 0 < l+ < K+ (initial-state collinear, real interference cut).")
