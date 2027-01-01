"""g0, hard part. Run python3 scripts/gluon_kernel_check.py (NumPy and SciPy).

Compare the four gamma-matrix traces against PartonicRealZ [G.37.G5],
then integrate the latter and compare [G.37.G7–9] with the study kernel.
Use real negative epsilon for integrals. Only the continued formulas are
tested at positive epsilon. No target amplitude or PDF model is needed.
"""
from math import gamma, log, pi, sqrt
from itertools import product

import numpy as np
from scipy.special import roots_jacobi

import gluon_fusion_lib as fusion


def partonic(z, q2, eps, y):
    """[G.37.G5a,b] before the common sphereIntegral."""
    return np.array([
        8 * (eps - 1) * (2*y*y - 2*y + 2*z*z - 2*z + 1 - eps) / (y * (y - 1)),
        8 * (1 - z) * q2 / z * np.ones_like(y),
    ])


def trace_sum(z, q2, eps, y, pair):
    """On-shell momenta in the rest frame of k + q with p1+ = y (k + q)+."""
    mass = sqrt(q2 * (1 - z) / z)
    k = fusion.lc(mass / (sqrt(2) * (1 - z)), 0)
    total = np.array([mass, 0., 0., 0., 0., 0.])
    q = total - k
    angles, weights = fusion.sphere(eps)
    p1 = np.zeros((len(weights), 6))
    p1[:, 0] = mass / 2
    p1[:, 3] = (y - .5) * mass
    p1[:, [1, 2, 4]] = mass * sqrt(y * (1 - y)) * angles
    graphs = fusion.traces(p1, total - p1, k, q, k, pair, 4 - 2*eps)
    return graphs.sum(axis=(0, 1)) @ weights


def integrated(z, q2, eps, mu):
    """[G.37.G5–7] with the endpoint weight included in Gauss-Jacobi quadrature."""
    if not -1 < eps < 0:
        raise ValueError('The ordinary phase-space integral requires negative epsilon')
    dim = 2 - 2*eps
    alpha = -1 - eps
    nodes, weights = roots_jacobi(8, alpha, alpha)
    y = (nodes + 1) / 2
    # Convert [-1,1] to [0,1] and divide out the quadrature weight.
    w = weights * 2**(-1 - 2*alpha) / (y * (1-y))**alpha
    radius_sq = q2 * (1-z) / z * y * (1-y)
    sphere = pi**(dim/2) / gamma(dim/2) * radius_sq**((dim-2)/2)
    loop = (4*pi)**2 / (2*pi)**(4-2*eps)
    pref = pi / 2 / dim * .5 * mu**(2*eps) * loop
    wg, wpp = pref * (partonic(z, q2, eps, y) @ (sphere * w))
    # [GE.E23b] photonSplit with P=k and k²=0. [G.37.G7] divides F2 by z.
    pq = q2 / (2*z)
    pt2 = pq**2 / q2
    f1 = (wg + wpp / pt2) / dim
    f2_over_z = (2*z*wg + (dim+1)*8*z**3/q2*wpp) / dim / z
    return np.array([f1, f2_over_z])


def closed(z, q2, eps, mu):
    """gluonPref and gluonCoef [G.37.G8], regular part of [G.37.G9]."""
    b1 = gamma(-eps)**2 / gamma(-2*eps)
    b2 = gamma(1-eps)**2 / gamma(2-2*eps)
    c0 = 4*(1-eps)*b1 - 8*b2
    c1 = -8*b1 + 16*(3-2*eps)*b2/(1-eps)
    pref = .5 * (4*pi)**eps / gamma(1-eps) * mu**(2*eps) * q2**(-eps) / (2-2*eps)
    return pref * z**eps * (1-z)**(-eps) * (c0 + c1*z - c1*z*z)


def continued(z, q2, eps, mu):
    """Study §4 longitudinal difference and [G.37.G8] at nonzero epsilon."""
    c2 = closed(z, q2, eps, mu)
    b2 = gamma(1-eps)**2 / gamma(2-2*eps)
    scale = .5 * (4*pi*mu**2*z/(q2*(1-z)))**eps / gamma(1-eps)
    return np.array([c2/2 - 8*scale*z*(1-z)*b2/(1-eps), c2])


def finite_limit(z, q2, mu):
    """D3 per quark and antiquark with Born weights 1/2 and 1."""
    pqg = z*z + (1-z)**2  # 2 T_F = 1
    weights = np.array([1., 2.])

    def subtracted(eps):
        counterterm = -(4*pi)**eps / gamma(1-eps) * pqg / eps
        return continued(z, q2, eps, mu) - weights * counterterm

    # Symmetric extrapolation cancels the linear term on the continued side.
    h = 1e-5
    limit = (subtracted(h) + subtracted(-h)) / 2
    expected = weights * (pqg*log(q2*(1-z)/(mu**2*z)) + weights*4*z*(1-z) - 1)
    np.testing.assert_allclose(limit, expected, atol=2e-7, rtol=2e-7)


def main():
    for z, eps, y in product((.13, .5, .88), (-.2, 0., .3), (.07, .41, .83)):
        pair = np.diag([0., 1., 0., 0.])
        actual = trace_sum(z, 40., eps, y, pair)
        np.testing.assert_allclose(actual, partonic(z, 40., eps, y)/(2-2*eps),
                                   rtol=1e-10, atol=1e-10)
    print('27 pointwise trace comparisons passed')
    for z, q2, eps, mu in product((.03, .3, .5, .97), (2., 40.), (-.35, -.08, .1), (1., 3.)):
        expected = np.array([fusion.Cbare(z, q2, eps, i) for i in (1, 2)]) * mu**(2*eps)
        np.testing.assert_allclose(continued(z, q2, eps, mu), expected, rtol=1e-10)
        if eps < 0:
            np.testing.assert_allclose(integrated(z, q2, eps, mu), expected, rtol=1e-10)
    for z, q2, mu in product((.03, .3, .5, .97), (2., 40.), (1., 3.)):
        finite_limit(z, q2, mu)
    print('F1 and F2/z each passed 48 continued, 32 integrated and 16 subtraction checks')


if __name__ == '__main__':
    main()
