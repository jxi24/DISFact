#!/usr/bin/env python3
"""Independent one-loop pole check for B94 items 2, 3 and B93 (Feynman gauge, massless quarks, k^2 < 0, MS-bar).

Paper-side check, no proof and not the project's evaluator.  Needs numpy and scipy.  D = 4 - 2 eps; IR integrals need eps < 0.
Unit: a = g^2 C_F S_eps / (16 pi^2); true field counterterm d2 = -a/eps.  Every graph is given relative to the Born cut
graph, whose p^2-dependence is delta(s), s = p^2 the mass^2 of the struck system (k = target leg, p = k + q).

(1) struck-line self-energy, real cut: a) discontinuity of (-s-i0)^(-eps)/s from the Feynman-parameter bubble;
    b) two-body phase space times the explicit Dirac trace.  Both must give a s^(-1-eps)(1 + O(eps)), pole -a/eps.
(2) vertex: collinear pole of the virtual cut (p^2 = 0) against the real cut (Cutkosky, angular integral), scalar triangle.
(3) pole ledger for DIS, PDF and coefficient in all variants.
"""
import numpy as np
from scipy.integrate import quad
from scipy.special import gamma as G

F = lambda s: np.exp(-s) * (1 + 0.7 * s)      # smooth test function standing for the target factor, F(0) = 1


def moment(h, eps):
    """int_0^inf ds s^(-1-eps) h(s) F(s) for eps < 0, with u = s^(-eps)."""
    n = -eps
    return quad(lambda u: h(u ** (1 / n)) * F(u ** (1 / n)), 0, 45 ** n, limit=400, epsabs=1e-11)[0] / n


# ---- (1a) discontinuity.  sigma(s) = -(1-eps) B0(s) is the coefficient of pslash in Sigma, in units of a
def struck_disc(eps, s):
    # B0(s + i0) = Gamma(eps) int_0^1 dz (-z(1-z)(s + i0))^(-eps)
    zint = quad(lambda z: (z * (1 - z)) ** (-eps), 0, 1)[0]
    B0 = G(eps) * zint * np.exp(1j * np.pi * eps) * s ** (-eps)
    # the factor G(1-eps) converts (4 pi)^eps to S_eps = (4 pi)^eps / G(1-eps)
    return -(1 / np.pi) * (-(1 - eps) * B0 / s).imag * G(1 - eps)     # Born: -(1/pi) Im 1/(s+i0) = delta(s)


# ---- (1b) phase space: -tr[n P g^al p' g_al P] / s^2 averaged over the two-body final state, D-dim gamma algebra
GA = [np.array(m, complex) for m in (
    np.kron([[0, 1], [1, 0]], np.eye(2)), np.kron([[0, 1], [-1, 0]], [[0, 1], [1, 0]]),
    np.kron([[0, 1], [-1, 0]], [[0, -1j], [1j, 0]]), np.kron([[0, 1], [-1, 0]], [[1, 0], [0, -1]]))]
MET = [1, -1, -1, -1]
sl = lambda p: sum(MET[m] * p[m] * GA[m] for m in range(4))


def struck_phase(eps, s):
    P = np.array([np.sqrt(s + 0.3), 0.1, 0.2, np.sqrt(0.25)])
    E = np.sqrt(s)
    n = np.array([1, 0, 0, -1.0])

    def boost(v):  # rest frame -> frame where the system has momentum P
        pv = v[1:] @ P[1:]
        e = (P[0] * v[0] + pv) / E
        return np.concatenate([[e], v[1:] + P[1:] * (v[0] + e) / (E + P[0])])

    def tr(c, ph):
        w = np.sqrt(1 - c * c)
        pp = boost(E / 2 * np.array([1, w * np.cos(ph), w * np.sin(ph), c]))
        contr = -(2 - 2 * eps) * sl(pp)                   # g^al p' g_al in D dimensions
        return -np.trace(sl(n) @ sl(P) @ contr @ sl(P)).real / s ** 2
    phis = np.arange(8) * 2 * np.pi / 8 + 0.1
    w = lambda c: (1 - c * c) ** (-eps)
    av = quad(lambda c: w(c) * np.mean([tr(c, f) for f in phis]), -1, 1)[0] / quad(w, -1, 1)[0]
    born = np.trace(sl(n) @ sl(P)).real                   # Born: tr[n p] * delta(s)
    # g^2 C_F Phi_2 / (2 pi) with Phi_2 = (1/8pi)(4 pi/s)^eps G(1-eps)/G(2-2eps), in units of a (S_eps = (4pi)^eps/G(1-eps))
    return av / born * G(1 - eps) ** 2 / G(2 - 2 * eps) * s ** (-eps)


# ---- (2) scalar triangle, k^2 = -K, q^2 = -Q2
def tri_virtual(eps, K, Q2):
    z = quad(lambda z: (z * Q2 + (1 - z) * K) ** (-1 - eps), 0, 1)[0]
    return -G(1 + eps) * G(-eps) * G(1 - eps) / G(1 - 2 * eps) * z


def tri_real(eps, K, Q2):
    """returns h(s) with Im C0(s)/pi = s^(-eps) h(s)."""
    c0 = G(1 - eps) / G(2 - 2 * eps)
    nrm = quad(lambda c: (1 - c * c) ** (-eps), -1, 1)[0]

    def h(s):
        A = (s + Q2 - K) / 2                              # 2 k.l = A - sqrt(A^2 + s K) c
        B = np.sqrt(A * A + s * K)
        return c0 * quad(lambda c: (1 - c * c) ** (-eps) / (-K - (A - B * c)), -1, 1)[0] / nrm
    return h


def ledger():
    """Poles in units of d2 = -a/eps, as (delta part): entries are multiples of Born; V = ladder + Wilson UV pole of the PDF."""
    dis = {'vertex x2 (UV)': -2, 'ctCurrent x2': +2, 'leg self-energy x2': +2, 'ctQuark on legs x2': -2,
           'struck line, all cuts': +1, 'cut-line ctQuark x2': 0, 'ladder': 0, 'vertex IR, real + virtual': 0}
    legs = ('leg self-energy x2', 'ctQuark on legs x2')
    print('(3) pole ledger, units d2 = -a/eps times Born')
    for name, cut, drop in (('as evaluated now', 0, False), ('cut-line ctQuark = -d2/2 each', -1, False),
                            ('full-blob, as evaluated', 0, True), ('full-blob + cut-line -d2/2 each', -1, True)):
        d = dict(dis)
        d['cut-line ctQuark x2'] = cut
        if drop:
            d = {k: v for k, v in d.items() if k not in legs}
        print('    DIS  %-34s sum = %+d' % (name, sum(d.values())))
    # PDF: V + (legs + their ct) + Z1 = 0.  Coefficient: Fhat - fhat finite.
    for name, legsum in (('now (PDF ctQuark pair = 0)', 2), ('B94-3 (A)', 0), ('full-blob', 0)):
        print('    PDF  %-34s Z1 = -V %+d d2' % (name, -legsum))
    # On shell k^2 = 0, everything scaleless except the real cuts and the vertex: with all residues Fhat = -(V + d2) (collinear
    # pole, -2 P_qq a/eps); without the cut-line term one d2 more.  fhat = Z1 - d2 (residue of the external leg).
    for name, fhat in (('as evaluated now', 0), ('cut-line fixed', -1)):
        print('    COEF %-34s Fhat = -V %+d d2, needs Z1 = -V %+d d2' % (name, fhat, fhat + 1))
    # number sum rule: V eps/a = [4x/(1-x)]_+ + 2(1-x), integral 1, i.e. V + d2 = (a/eps) 2 P_qq integrates to 0
    print('    int_0^1 V eps/a = %.6f (must be 1: V + d2 integrates to 0)' % quad(lambda x: 2 * (1 - x), 0, 1)[0])


if __name__ == '__main__':
    print('(1) struck real cut / (a s^(-1-eps)):  disc      phase space')
    for eps in (-0.2, -0.05, -0.01, -0.001):
        print('    eps %-7g s = 0.8, 0.01:  ' % eps, ' '.join('%.6f %.6f |' % (
            struck_disc(eps, s) * s ** (1 + eps), struck_phase(eps, s) * s ** (1 + eps)) for s in (0.8, 0.01)))
    for eps in (-0.1, -0.03, -0.01, -0.003):
        c = struck_disc(eps, 1.0)
        m = c * moment(lambda s: 1.0, eps)
        print('    eps %-7g int ds real(s) F(s) = %10.4f   eps * it = %.5f (pole -1)   + 1/eps = %8.4f' % (eps, m, eps * m, m + 1 / eps))
    K, Q2 = 1.3, 7.0
    print('(2) vertex, collinear pole: expected residue f = ln(Q2/K)/(Q2-K) = %.5f' % (np.log(Q2 / K) / (Q2 - K)))
    for eps in (-0.1, -0.03, -0.01):
        v = tri_virtual(eps, K, Q2)
        r = moment(tri_real(eps, K, Q2), eps)
        # total: -(1/pi) Im[C0(s)/(s+i0)] -> C0(0) delta(s) - (1/pi) Im C0(s)/s
        print('    eps %-6g eps*virtual = %.5f  eps*real = %.5f  sum = %.5f' % (eps, eps * v, -eps * r, v - r))
    ledger()
