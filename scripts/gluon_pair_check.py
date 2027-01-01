"""g0 pair checks. Run python3 scripts/gluon_pair_check.py with NumPy and SymPy.

D4 supplies an already Fourier-transformed, contravariant pair including
propagators. No further propagator, colour average or Fourier factor is applied.
The non-D1 inputs are diagnostic tensors, not proposed physical targets.
"""
from itertools import product
from math import gamma, pi, sqrt

import numpy as np

import gluon_fusion_lib as ref
import gluon_pdf_check_d as staged
from gluon_projection_check import project


def dot(a, b):
    return a[..., 0]*b[..., 0] - np.sum(a[..., 1:]*b[..., 1:], axis=-1)


def trace(*word):
    """Normalized Clifford trace by anticommutation, with tr(1)/4 = 1."""
    if not word:
        return 1.
    return sum((-1)**(j+1) * dot(word[0], word[j]) *
               trace(*word[1:j], *word[j+1:]) for j in range(1, len(word)))


def fusion_graphs(k, left, right, eps):
    """Compare ordered closed chains before angular integration, graph by graph."""
    target, q = ref.kin(.18, 5., 1.)
    total = k+q
    mass = sqrt(dot(total, total))
    # Select a unit spacelike vector orthogonal to total, including a
    # regulated component, and split total into two null momenta.
    v = np.array([0., .6, .1, .2, .5, 0.])
    v -= total*dot(total, v)/mass**2
    p1 = (total + mass*v/sqrt(-dot(v, v)))/2
    p2 = total-p1
    r, s = k-p2, p1-k
    r, s = r/dot(r, r), s/dot(s, s)

    def chains(photon):
        a = [(photon, r, left), (left, s, photon)]
        b = [(right, r, photon), (photon, s, right)]
        # The spin trace contributes 4, with positive loop/cut sign.
        return 4*np.array([[trace(p1, *u, p2, *w) for w in b] for u in a])

    metric = sum(c*chains(axis) for c, axis in
                 zip((-1, 1, 1, 1, 1, -1-2*eps), np.eye(6)))
    pair = np.outer(left[:4], right[:4])
    expected = ref.traces(p1[None], p2[None], k, q, target, pair, 4-2*eps)
    np.testing.assert_allclose(np.stack([metric, chains(target)], axis=2),
                               expected[..., 0], atol=1e-9, rtol=1e-10)


def pdf_graphs(k, left, right, x, eps):
    """[G.38.E6] ladder and Wilson replacements for M = left ⊗ right.

    Use P+ = 1. The spectator is on shell. After azimuthal averaging the
    numerator is at most quadratic in squared relative transverse momentum X. Integrate
    each monomial by continuation of its radial beta integral.
    """
    n = np.array([1., 0., 0., -1., 0., 0.])/sqrt(2)
    kp = dot(n, k)
    p = kp - x
    if p <= 0:
        return np.zeros((2, 2))
    y = p/kp
    scale = -dot(k, k)*y*(1-y)
    # Signed coordinate axes reproduce the transverse second moments.
    directions = np.vstack([np.eye(3), -np.eye(3)])
    weights = np.tile([1., 1., -2*eps], 2)/(2*(2-2*eps))

    def numerator(X):
        transverse = y*k[[1, 2, 4]] + sqrt(X)*directions
        minus = np.sum(transverse**2, axis=1)/(2*p)
        l = np.zeros((6, 6))
        l[:, 0], l[:, 3] = (p+minus)/sqrt(2), (p-minus)/sqrt(2)
        l[:, [1, 2, 4]] = transverse
        r = k-l
        a, b = -dot(n, left)/kp, -dot(n, right)/kp
        return np.array([[trace(n, r, left, l, right, r), b*trace(n, r, left, l)],
                         [a*trace(n, l, right, r), a*b*trace(n, l)]]) @ weights

    c0 = numerator(0.)
    first = numerator(scale)-c0
    c2 = (numerator(2*scale)-c0-2*first)/(2*scale**2)
    c1 = first/scale - scale*c2
    np.testing.assert_allclose(numerator(3*scale), c0+3*scale*c1+9*scale**2*c2,
                               rtol=1e-11, atol=1e-11)
    result = np.zeros((2, 2))
    # The double Wilson term is scaleless.
    for i, j, poles in ((0, 0, 2), (0, 1, 1), (1, 0, 1)):
        for order, c in enumerate((c0, c1, c2)):
            a = 1-eps+order
            result[i, j] += (c[i, j]*(-y)**poles*scale**(a-poles)
                             * gamma(a)*gamma(poles-a)/gamma(poles))
    # pdfJunction supplies γ+/2 and trace() returns tr/4. T_F = 1/2.
    junction = 4 / 2
    return .5*(4*pi)**eps/gamma(1-eps)/p * junction * result


def gaussian(tree):
    """[G2.g1] Integrate at fixed K = ξP+ after the plus delta.

    Hermite weights include exp(-((k-)² + kx² + ky²)). The two transverse
    entries are 1 + kx² and 2 + ky², giving a total Gaussian moment of 4.
    """
    nodes, weights = np.polynomial.hermite.hermgauss(3)
    for kp in (.26, 1.7):
        total = 0.
        for (m, wm), (x, wx), (y, wy) in product(zip(nodes, weights), repeat=3):
            pair = np.diag([0., 1+x*x, 2+y*y, 0.])
            total += wm*wx*wy*staged.value(tree, (kp, m, x, y, 0.), None, np.eye(8), pair)
        expected = 8*kp*4*pi**1.5/(2*pi)**4
        np.testing.assert_allclose(total/(2*pi)**4, expected, rtol=1e-12)


def main():
    tree, = staged.klass(0, 'g/g')
    gaussian(tree)
    rng = np.random.default_rng(393)
    for kp in (.46, 1.3):
        k = ref.lc(kp, -.37, (.26, -.19))
        kl = staged.to_lc(k)
        for d1 in (True, False):
            left, right = rng.normal(size=(2, 6))
            left[4:] = right[4:] = 0
            if d1:
                left[3], right[3] = -left[0], -right[0]
            pair = np.outer(left[:4], right[:4])
            mlc = np.outer(staged.to_lc(left)[:4], staged.to_lc(right)[:4])
            projected = project(mlc, np.array(kl[:4]))
            np.testing.assert_allclose(projected, ref.tilde(pair, k)[1:3, 1:3], atol=1e-12)
            if d1:
                np.testing.assert_allclose(projected, pair[1:3, 1:3], atol=1e-12)
            colour = rng.normal(size=(8, 8))
            for eps in (-.2, .15):
                fusion_graphs(k, left, right, eps)
                value = staged.value(tree, kl, None, colour, pair, 4-2*eps)
                np.testing.assert_allclose(value, kp*np.trace(projected)*np.trace(colour), atol=1e-11)
                for x in (.12, .32, 1.1*kp):
                    actual = pdf_graphs(k, left, right, x, eps)
                    np.testing.assert_allclose(actual, ref.pdfq(k, pair, x, eps), rtol=1e-9, atol=1e-10)
    print('2 Gaussian integrals, 4 tensor projections, 8 fusion graph arrays, 8 tree values and 24 quark PDF graph arrays passed')


if __name__ == '__main__':
    main()
