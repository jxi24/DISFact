"""Exact hadronic Born and cut-loop sign checks for arbitrary target entries.

The half-edge data are checked by BornCheck.handbag_chain_orientations. GE.E22
uses the left cut representative in both chains (B49). Both currents are colour
identities (N.R2), so the colour deltas leave one common target colour.
BornCheck also fixes the half-edge data for the fusion and gluon PDF words.
Their four-dimensional contractions use exact momenta and matrices.
"""

from itertools import product

import sympy as sp
from sympy.physics.matrices import mgamma

from dirac_d import _contract_all, d


def check_handbag(chain, left_cut, cut_partner):
    """Evaluate the coefficient of each target spin and diagonal colour entry."""
    first, cut, last = chain
    physical_edge = {left_cut: left_cut, cut_partner: left_cut}[cut]
    cut_slash = {left_cut: 1, cut_partner: -1}[physical_edge]
    qminus, x, charge = sp.symbols("qminus x e_f", positive=True)
    gamma_plus = (mgamma(0) + mgamma(3)) / sp.sqrt(2)

    # GE.E24c: opposite current phases; GE.E24d: matrix order is last to first.
    currents = (sp.I * charge) * (-sp.I * charge)
    label = 1 / (sp.factorial(3) * sp.factorial(6))
    photon = ("i", "mu")
    metric = _contract_all({(photon, "n", photon): cut_slash * currents * qminus})
    assert list(metric) == [("n",)]
    # GE.E23b: a_F2 tends to 2x/(d-2), b_F2/a_F2 = (d-1)/Ptilde^2.
    # Pslash gamma+ Pslash has fixed target scales so the b_F2 term is power suppressed.
    dis_matrix = label / (4 * sp.pi) * (-2 * x / (d - 2)) * metric[("n",)] * gamma_plus
    pdf_matrix = label * gamma_plus / 2  # GE.E32c, GE.E13b

    # Half-edges 0 and 1 are the target legs; pair[4] = 1, pair[3] = 0.
    row, column = {4: 1, 3: 0}[last], first
    # PDF matrix indices are ordered the same way as DIS in each channel.
    assert (row, column) == ((1, 0) if cut == left_cut else (0, 1))
    for colour in range(3):
        # Independent symbols for both target spin indices, at identical momenta.
        amplitude = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"T_{i}{j}_{colour}"))
        dis = sum(dis_matrix[i, j] * (amplitude[i, j] if row == 0 else amplitude[j, i])
                  for i in range(4) for j in range(4))
        pdf = sum(pdf_matrix[i, j] * (amplitude[i, j] if row == 0 else amplitude[j, i])
                  for i in range(4) for j in range(4))
        # Q-G5: same target loop measure. The DIS cut gives pi/qminus times
        # the same plus-momentum delta as the PDF operator.
        cut_jacobian = sp.pi / qminus
        assert sp.simplify(dis - x * charge**2 * qminus / sp.pi * pdf) == 0
        assert sp.simplify(cut_jacobian * dis - x * charge**2 * pdf) == 0


GAMMA = [mgamma(mu, lower=True) for mu in range(4)]
METRIC = sp.diag(1, -1, -1, -1)


def slash(p):
    return sum((p[mu] * GAMMA[mu] for mu in range(4)), sp.zeros(4))


def square(p):
    return (p.T * METRIC * p)[0]


def dirac_adjoint(matrix):
    return GAMMA[0] * matrix.H * GAMMA[0]


def check_fusion():
    # Exact two-body phase point: Q² = 1, z = 1/2, y = 4/5.
    p = sp.Matrix([1, 0, 0, 1])
    q = sp.Matrix([0, 0, 0, -1])
    ell = sp.Matrix([sp.Rational(1, 2), sp.Rational(2, 5), 0, sp.Rational(3, 10)])
    anti = p + q - ell
    assert square(ell) == square(anti) == square(p) == 0
    assert ell[0] > 0 and anti[0] > 0
    cut_ell, cut_anti = slash(ell), slash(anti)
    # Couplings are stripped from the trace. Keep the GE.E22/GE.E24c phases
    # and the two distinct uncut propagator denominators.
    r_u, r_t = ell - q, ell - p
    u, t = slash(r_u) / square(r_u), slash(r_t) / square(r_t)

    def graph_trace(mu, alpha, nu, beta, left_first, right_first):
        # GE.E24f matrix order, cyclically started at outgoing edge 4.
        # Edges 4 and 8 use the physical cut slashes at 4 and 9.
        v1, v2, l2 = (GAMMA[alpha], GAMMA[mu], u) if left_first else (
            GAMMA[mu], GAMMA[alpha], t)
        v3, v4, l6 = (GAMMA[nu], GAMMA[beta], u) if right_first else (
            GAMMA[beta], GAMMA[nu], t)
        l2, l6 = sp.I * l2, -sp.I * l6
        v1, v2, v3, v4 = sp.I * v1, sp.I * v2, -sp.I * v3, -sp.I * v4
        loop_factor = (-1) ** 0  # BornCheck.fusion_cycle_sign
        return loop_factor * sp.trace(cut_ell * v2 * l2 * v1 * cut_anti * v4 * l6 * v3)

    def amplitude_terms(mu, alpha):
        return {True: GAMMA[mu] * u * GAMMA[alpha], False: GAMMA[alpha] * t * GAMMA[mu]}

    tensor = {}
    for mu, alpha, nu, beta in product(range(4), repeat=4):
        terms = []
        for left_first, right_first in product((False, True), repeat=2):
            graph = graph_trace(mu, alpha, nu, beta, left_first, right_first)
            left = amplitude_terms(mu, alpha)[left_first]
            right = amplitude_terms(nu, beta)[right_first]
            assert graph == sp.trace(cut_ell * left * cut_anti * dirac_adjoint(right))
            terms.append(graph)
        tensor[mu, alpha, nu, beta] = sum(terms)

    # Each equality holds for an independent target spin entry (alpha, beta).
    # The common colour trace is Tr(T^a T^b) = delta_ab/2, so it holds for
    # independent target colours as well. The tensor, label and 1/(4π) factors
    # are common to the sewn graph and the amplitude product.
    squares = [tensor[mu, alpha, mu, alpha] for mu, alpha in product((1, 2), repeat=2)]
    assert all(value >= 0 for value in squares) and sum(squares) > 0
    # Specialize the target to the transverse gluon spin sum. Strip its
    # average and T_R as in G.37.G1/G3, then compare both photon projections.
    lg = sum(-METRIC[mu, mu] * tensor[mu, alpha, mu, alpha]
             for mu in range(4) for alpha in (1, 2))
    lpp = sum(p[mu] * p[nu] * tensor[mu, alpha, nu, alpha]
              for mu, nu in product(range(4), repeat=2) for alpha in (1, 2))
    y, z = sp.Rational(4, 5), sp.Rational(1, 2)
    assert lg == -8 * (2*y**2 - 2*y + 2*z**2 - 2*z + 1) / (y * (y - 1))
    assert lpp == 8 * (1 - z) / z


def check_gluon_pdf():
    # Incoming light-front p⁺ = sqrt(2), active fraction z and transverse r.
    z, r = sp.symbols("z r", positive=True)
    p = sp.Matrix([1, 0, 0, 1])
    spectator_minus = r**2 / (4 * (1 - z))
    spectator = sp.Matrix([1 - z + spectator_minus, -r, 0, 1 - z - spectator_minus])
    active = p - spectator
    assert sp.simplify(square(spectator)) == 0
    active_line = slash(active) / sp.factor(square(active))
    junction = (mgamma(0) + mgamma(3)) / (2 * sp.sqrt(2))
    cut = slash(spectator)  # physical half-edge 5, not outgoing-quark half-edge 4
    transverse = 0
    for alpha, beta in product(range(4), repeat=2):
        # GE.E32e, cyclically started at the PDF junction. The two uncut
        # propagators and the two couplings have conjugate phases.
        left = (sp.I * active_line) * (sp.I * GAMMA[alpha])
        right = (-sp.I * GAMMA[beta]) * (-sp.I * active_line)
        graph = (-1) ** 0 * sp.trace(junction * left * cut * right)
        amplitude = active_line * GAMMA[alpha]
        sewn = sp.trace(junction * amplitude * cut * dirac_adjoint(active_line * GAMMA[beta]))
        assert sp.simplify(graph - sewn) == 0
        if alpha == beta and alpha in (1, 2):
            transverse += graph
    # The stripped numerator contains the positive q-from-g splitting polynomial.
    assert sp.simplify(transverse - 4 * sp.sqrt(2) * (1 - z) * (z**2 + (1-z)**2) / r**2) == 0


if __name__ == "__main__":
    import argparse

    chains = {"quark": (0, 2, 4), "antiquark": (1, 5, 3)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("channel", nargs="?", choices=(*chains, "fusion", "gluon-pdf"))
    args = parser.parse_args()
    for name, chain in chains.items():
        if args.channel in (None, name):
            check_handbag(chain, 2, 5)
            print(f"{name} hadronic Born / tree PDF coefficient: +x e_f²")
    if args.channel in (None, "fusion"):
        check_fusion()
        print("hadronic fusion: positive sewn trace and partonic photon projections")
    if args.channel in (None, "gluon-pdf"):
        check_gluon_pdf()
        print("hadronic quark PDF from a gluon: positive sewn trace")
