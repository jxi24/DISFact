"""Exact leading-power check of GE.E26 against GE.E26a for an arbitrary target.

The half-edge data are checked by BornCheck.handbag_chain_orientations. GE.E22
uses the left cut representative in both chains (B49). Both currents are colour
identities (N.R2), so the colour
deltas leave one common target colour. There is no closed fermion loop.
"""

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


if __name__ == "__main__":
    import argparse

    chains = {"quark": (0, 2, 4), "antiquark": (1, 5, 3)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("channel", nargs="?", choices=chains)
    args = parser.parse_args()
    for name in (chains if args.channel is None else [args.channel]):
        check_handbag(chains[name], 2, 5)
        print(f"{name} hadronic Born / tree PDF coefficient: +x e_f²")
