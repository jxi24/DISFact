"""#395/#396 numerical checks of the staged D2 and Wilson spin contractions.

Run python3 -B scripts/gluon_staged_check.py (NumPy). These are Python
transcriptions on the four fixed graph orders. They do not execute Lean or
check graph enumeration. Compare to the same six-axis reference as #393.
"""
from math import gamma, pi, sqrt

import numpy as np

import gluon_fusion_lib as ref
from gluon_pdf_lean_defs import GAM


# In four spin dimensions one additional spacelike generator suffices when
# only the spectator has a regulated component. DIS below uses physical p1,p2.
G0, GX, GY, GZ = GAM
G = np.array([*GAM, G0 @ GX @ GY @ GZ])
ETA = np.array([1., -1., -1., -1.])
N = np.array([1., 0., 0., -1.]) / sqrt(2)  # fusionWilsonSlot, covariant input
JUNCTION = (G0 + GZ) / (2*sqrt(2))


def slash(v):
    return v[0]*G0 - np.einsum('i,ijk->jk', v[1:5], G[1:])


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-9, atol=1e-10)


def d2(k, pair, eps):
    """[GE.E26h] Sum the two hard slots against the covariant target."""
    K = ref.plus(k)
    cov = pair * np.outer(ETA, ETA)
    weight = np.eye(4)[1:3] + np.outer(k[1:3]/K, N)
    projected = weight @ cov @ weight.T
    expected = ref.tilde(pair, k)[1:3, 1:3]
    close(projected, expected)

    # A collinear hard leg retains the physical k_T only in fusionWeight.
    P, q = ref.kin(.18, 5., 0.)
    hard = ref.lc(K, 0.)
    total = hard + q
    y = .37
    radius = sqrt(ref.dot(total, total)*y*(1-y))
    p1 = ref.lc(y*ref.plus(total), (1-y)*(total[0]-total[3])/sqrt(2),
                radius*np.array([.6, -.8]))
    p2 = total - p1
    r, s = hard-p2, p1-hard
    R, S = slash(r)/ref.dot(r, r), slash(s)/ref.dot(s, s)

    def cycle(photon):
        a = np.array([slash(p1) @ photon @ R @ G[1:3], slash(p1) @ G[1:3] @ S @ photon])
        b = np.array([slash(p2) @ G[1:3] @ R @ photon, slash(p2) @ photon @ S @ G[1:3]])
        return np.einsum('aixy,bjyx->abij', a, b)

    metric = sum(c*cycle(g) for c, g in zip([*-ETA, -2*eps], G))
    # All extra photon axes have identical contractions here.
    tensors = np.stack([metric, cycle(slash(P))], axis=2)
    hard_pair = np.einsum('ia,jb,...ij->...ab', weight, weight, tensors)
    staged = np.einsum('ab,...ab->...', cov, hard_pair)
    M = np.zeros((4, 4))
    M[1:3, 1:3] = expected
    oracle = ref.traces(p1[None], p2[None], hard, q, P, M, 4-2*eps)[..., 0]
    close(staged, oracle)


def wilson(k, pair, x, eps, d1):
    """[GE.E32f1] Single and double Wilson ends at P+ = 1, μ = 1."""
    K = ref.plus(k)
    p = K-x
    y = p/K
    scale = -ref.dot(k, k)*y*(1-y)
    cov = pair * np.outer(ETA, ETA)
    # Coupling stripped. The Wilson vertex times its line gives -n/K.
    w = -N/K
    # The remaining trace has at most two transverse momenta after
    # averaging. Signed coordinate axes reproduce the continued moments.
    weights = np.tile([1., 1., -2*eps], 2)/(2*(2-2*eps))

    def numerator(X):
        terms = []
        for axis in np.vstack([np.eye(3), -np.eye(3)]):
            t = y*k[[1, 2, 4]] + sqrt(X)*axis
            l = ref.lc(p, (t @ t)/(2*p), t[:2])
            l[4] = t[2]
            L, R = slash(l), slash(k-l)
            a = np.trace(JUNCTION @ R @ G[:4] @ L, axis1=1, axis2=2)
            b = np.trace(JUNCTION @ L @ G[:4] @ R, axis1=1, axis2=2)
            terms.append([a @ cov @ w, w @ cov @ b, w @ cov @ w * np.trace(JUNCTION @ L)])
        if d1:
            close(terms, 0.)
        return weights @ terms

    c0 = numerator(0.)
    delta = numerator(scale)-c0
    close(numerator(2*scale), c0+2*delta)
    # Check the double-Wilson numerator before its scaleless radial integral.
    plus = np.array([1., 0., 0., 1.]) / sqrt(2)
    close(c0[2], 2*p*(plus @ pair @ plus)/K**2)
    close(delta[2], 0.)
    # One propagator -y/(X+scale). The constant and X/scale terms have
    # opposite continued beta integrals by Γ(z+1) = z Γ(z).
    radial = -y * scale**(-eps) * gamma(1-eps)*gamma(eps)
    result = (4*pi)**eps/gamma(1-eps) * .5/p * radial * (c0-delta)
    oracle = ref.pdfq(k, pair, x, eps)
    close(result[:2], oracle[[0, 1], [1, 0]])
    close(oracle[1, 1], 0.)


def main():
    rng = np.random.default_rng(397)
    for K in (.46, 1.3):
        k = ref.lc(K, -.37, (.26, -.19))
        for d1 in (False, True):
            pair = rng.normal(size=(4, 4))  # ordered, generally nonsymmetric
            if d1:
                pair[3] = -pair[0]
                pair[:, 3] = -pair[:, 0]
            for eps in (-.2, .15):
                d2(k, pair, eps)
                for x in (.12, .32):
                    wilson(k, pair, x, eps, d1)
    print('8 D2 arrays (four graphs, two projections) and 16 Wilson triples passed')


if __name__ == '__main__':
    main()
