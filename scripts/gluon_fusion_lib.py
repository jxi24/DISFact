"""Shared engine for the gluon-channel study (NOTES/study-gluon-physics.md).  numpy only.

gamma*(q) + g*(k) -> q(p1) qbar(p2), d = 4 - 2 eps, mu = 1, T_F = 1/2, coefficient of a_s = (g_s/4pi)^2, charge^2 = 1.
Light-cone components v^pm = (v0 +- v3)/sqrt2 (Q1).  M[mu,nu] = colour-summed, contravariant gluon pair amplitude
(mu left, nu right), ordered (0,1,2,3).  Transverse space: 2 physical dimensions + (-2 eps) extra ones.  The extra component of
the loop momentum is put on a fifth axis; the photon index runs over 5 axes plus (d-5) copies of a sixth.
"""
import sys; sys.dont_write_bytecode = True
import numpy as np
from math import gamma as G, pi, sqrt
TF = 0.5
s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1]).astype(complex)
def kr(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
_e = [kr(sx, s0, s0), kr(sy, s0, s0), kr(sz, sx, s0), kr(sz, sy, s0), kr(sz, sz, sx), kr(sz, sz, sy)]   # Euclidean
GAM = np.array([_e[0]] + [1j * x for x in _e[1:]])            # gamma^M upper, metric (+-----)
g6 = np.array([1., -1, -1, -1, -1, -1])
GLO = GAM * g6[:, None, None]                                 # lower index
def sl(v): return np.einsum('...m,mab->...ab', v, GLO)
def dot(a, b): return np.sum(a * b * g6, -1)
def lc(p, m, t=(0., 0.)): return np.array([(p + m) / sqrt(2), t[0], t[1], (p - m) / sqrt(2), 0, 0])
def plus(v): return (v[..., 0] + v[..., 3]) / sqrt(2)
def Seps(e): return (4 * pi)**e / G(1 - e)
def split(d, P, q, Q2, i):                                    # GE.E23b photonSplit
    Pq = dot(P, q); Pt2 = dot(P, P) + Pq**2 / Q2
    return (1 / (d - 2), 1 / ((d - 2) * Pt2)) if i == 1 else (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2**2))
def sphere(e, nphi=6):
    """nodes (vx, vy, v5), weights: average over S^{d-3}, exact to degree 4, analytic in eps."""
    m1 = 1 / (1 - e); m2 = 2 / ((1 - e) * (2 - e))
    u = np.array([0, .5, 1]); w = np.linalg.solve(np.array([u**0, u, u**2]), np.array([1, m1, m2]))
    ph = 2 * pi * (np.arange(nphi) + .3) / nphi; n = []; ww = []
    for a, b in zip(u, w):
        for f in ph: n.append((sqrt(a) * np.cos(f), sqrt(a) * np.sin(f), sqrt(1 - a))); ww.append(b / nphi)
    return np.array(n), np.array(ww)
def tilde(M, k):
    """M~ = M - k M^{+.}/k+ - M^{.+} k/k+ + k k M^{++}/k+^2 (field-strength form; M~^{+.} = 0)"""
    n = np.array([1, 0, 0, 1.]) / sqrt(2); kk = k[:4]; kp = plus(k)
    a = n @ M; b = M @ n
    return M - np.outer(kk, a) / kp - np.outer(b, kk) / kp + np.outer(kk, kk) * (n @ M @ n) / kp**2
def trT(M): return M[1, 1] + M[2, 2]
def amps(p1, p2, k, q):
    """matrices A1^{al mu}, A2^{al mu} (upper indices), shape (N,6,4,8,8), and their reversals"""
    r1 = k - p2; r2 = p1 - k; R1 = sl(r1) / dot(r1, r1)[:, None, None]; R2 = sl(r2) / dot(r2, r2)[:, None, None]
    g4 = GAM[:4]
    A1 = np.einsum('aij,njk,mkl->namil', GAM, R1, g4, optimize=True); A2 = np.einsum('mij,njk,akl->namil', g4, R2, GAM, optimize=True)
    B1 = np.einsum('mij,njk,akl->namil', g4, R1, GAM, optimize=True); B2 = np.einsum('aij,njk,mkl->namil', GAM, R2, g4, optimize=True)
    return (A1, A2), (B1, B2)
def traces(p1, p2, k, q, P, M, d):
    """T[a][b] = (-g part, PP part), a,b in {1,2}: tr[p1 A_a p2 Bbar_b] M, tr 1 = 4"""
    A, B = amps(p1, p2, k, q); s1 = sl(p1); s2 = sl(p2); Ml = M * np.outer(g6[:4], g6[:4])
    wa = -g6 * np.array([1, 1, 1, 1, 1, d - 5]); Pl = P * g6; out = np.zeros((2, 2, 2, len(p1)), complex)
    for a in range(2):
        L = np.einsum('nij,namjk,nkl->namil', s1, A[a], s2, optimize=True); LP = np.einsum('namil,a->nmil', L, Pl)
        for b in range(2):
            BM = np.einsum('naoij,mo->namij', B[b], Ml, optimize=True)
            out[a, b, 0] = .5 * np.einsum('namij,namji,a->n', L, BM, wa, optimize=True)
            out[a, b, 1] = .5 * np.einsum('nmij,namji,a->n', LP, BM, Pl, optimize=True)
    return out
def kin(x, Q2, m2, Pp=1.0):
    xN = 2 * x / (1 + sqrt(1 + 4 * x * x * m2 / Q2))
    return lc(Pp, m2 / 2 / Pp), lc(-xN * Pp, Q2 / (2 * xN * Pp))
def trap(T, h):
    """trapezoidal rule in t = artanh(c): integrand analytic in |Im t| < pi/2, error ~ exp(-pi^2/h)"""
    n = int(np.ceil(T / h)); t = h * np.arange(-n, n + 1.); return t, h + 0 * t
def hard(k, M, x, Q2, m2, e, step=.4, i=(1, 2), cut=11.):
    """exact fusion at fixed gluon momentum k: {i: 2x2 array of graph values}, F_i = int d^4k/(2pi)^4 hard"""
    P, q = kin(x, Q2, m2); d = 4 - 2 * e; r = sqrt(Q2 / m2); ch, sh = (r + 1 / r) / 2, (r - 1 / r) / 2
    Lb = np.eye(6); Lb[0, 0] = Lb[3, 3] = ch; Lb[0, 3] = Lb[3, 0] = sh                  # boost to a frame where all components are O(Q)
    P, q, k = Lb @ P, Lb @ q, Lb @ k; M = Lb[:4, :4] @ M @ Lb[:4, :4].T; K = k + q; s = dot(K, K)
    if s <= 0: return {j: np.zeros((2, 2)) for j in i}
    ez = k - dot(k, K) / s * K; ez = ez / sqrt(-dot(ez, ez)); fr = [K / sqrt(s), ez]
    for t in (1, 2):
        v = np.eye(6)[t]
        for f in fr: v = v - dot(v, f) / dot(f, f) * f
        fr.append(v / sqrt(-dot(v, v)))
    e5 = np.eye(6)[4]; t, wt = trap(.5 * np.log(Q2 / m2 + 10) + cut, step)
    c = np.tanh(t); s2 = 1 / np.cosh(t)**2; n, wn = sphere(e)
    nv = n[:, 0:1] * fr[2] + n[:, 1:2] * fr[3] + n[:, 2:3] * e5
    p2 = .5 * K + .5 * sqrt(s) * (c[:, None, None] * ez + np.sqrt(s2)[:, None, None] * nv[None]); W = ((wt * s2 / 2 * (s2 / 4)**(-e))[:, None] * wn[None]).ravel()
    p2 = p2.reshape(-1, 6); Tr = np.einsum('abcn,n->abc', traces(K - p2, p2, k, q, P, M, d), W).real
    pre = .5 * Seps(e) * s**(-e) * TF; out = {}
    for j in i:
        a, b = split(d, P, q, Q2, j); out[j] = pre * (a * Tr[..., 0] + b * Tr[..., 1])
    return out
def Bt(a, b): return G(a) * G(b) / G(a + b)
def Cbare(z, Q2, e, i):
    """{T} kernel, both flows (q + qbar), F_2/x (i=2) or F_1 (i=1); IR pole continued from eps < 0"""
    d = 4 - 2 * e; pre = .5 * Seps(e) * (Q2 * (1 - z) / z)**(-e) * TF
    met = 4 * ((1 - e - 2 * z * (1 - z)) * Bt(-e, -e) - 2 * Bt(1 - e, 1 - e))         # sum of -g traces / (d-2) per unit M~jj
    kk = 4 / (1 - e) * Q2 * (1 - z) / z * Bt(1 - e, 1 - e)                                      # khat khat trace / (d-2)
    return pre * (met * 2 / (d - 2) + kk * 8 * z * z * (d - 1) / ((d - 2) * Q2)) if i == 2 else pre * (met / (d - 2) + kk * 4 * z * z / ((d - 2) * Q2))
def pdfq(k, M, x, e, Pp=1.0, parts=False):
    """quark PDF from the gluon pair at fixed k: 2x2 array (1 = ladder vertex, 2 = Wilson line) of
    phi(k), f_q(x) = int d^4k/(2pi)^4 phi; kappa integral in closed dim-reg form"""
    kp = plus(k); pp = kp - x * Pp; out = np.zeros((2, 2))
    if pp <= 0: return out
    y = pp / kp; z = 1 - y; V = -dot(k, k); D = y * z * V; n, wn = sphere(e); kT = np.array([k[1], k[2]])
    Ml = M * np.outer(g6[:4], g6[:4]); gp = (GAM[0] + GAM[3]) / sqrt(2); nn = np.array([1, 0, 0, -1.]) / sqrt(2)     # n^mu upper, n.v = v^+
    X = np.array([0, .4, 1., 1.7, 2.3]) * (V + .1); vals = np.zeros((2, 2, 5))
    for j, X0 in enumerate(X):                                                       # kappa^2 = X0, polynomial fit
        kap = sqrt(X0) * n; pT = kap[:, :2] + y * kT; pT2 = np.sum(pT**2, 1) + kap[:, 2]**2
        pm = pT2 / 2 / pp; p2 = np.stack([(pp + pm) / sqrt(2), pT[:, 0], pT[:, 1], (pp - pm) / sqrt(2), kap[:, 2], 0 * pm], -1)
        r = k - p2; R = sl(r); S2 = sl(p2); I = np.eye(8)
        B = [np.einsum('nij,mjk->nmik', R, GAM[:4]), -np.einsum('m,ij->mij', nn / kp, I)[None] + 0 * R[:, None]]   # numerators, 1/r^2 stripped
        C = [np.einsum('mij,njk->nmik', GAM[:4], R), B[1]]
        for a in range(2):
            for b in range(2):
                vals[a, b, j] = np.einsum('ij,nmjk,nkl,noli,mo,n->', gp, B[a], S2, C[b], Ml, wn, optimize=True).real * .5 * .5
    for a in range(2):
        for b in range(2):
            co = np.polynomial.polynomial.polyfit(X / X[-1], vals[a, b], 4) / X[-1]**np.arange(5); N = (a == 0) + (b == 0)
            if N == 0: continue                                                      # scaleless
            out[a, b] = (-y)**N * sum(co[j] * D**(j + 1 - e - N) * G(1 - e + j) * G(N - 1 - j + e) / G(N) for j in range(4))
    return Seps(e) * TF / pp * out
