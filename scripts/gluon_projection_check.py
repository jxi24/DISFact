#!/usr/bin/env python3
"""#351. Quark radiation in d=4, couplings and common colour stripped.
Run python3 -I scripts/gluon_projection_check.py with NumPy.
Compare the D2 projection of the analytic spin trace with the B144 term
list acting on an independent gamma-matrix trace, before phase space.
"""
import sys
from pathlib import Path
from types import SimpleNamespace

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gluon_pdf_lean_defs as pdf

METRIC = np.array([[0., 1., 0., 0.], [1., 0., 0., 0.],
                   [0., 0., -1., 0.], [0., 0., 0., -1.]])
G0, GX, GY, GZ = pdf.GAM
GAMMA = [(G0 + GZ) / np.sqrt(2), (G0 - GZ) / np.sqrt(2), GX, GY]


def project(M, k):
    # Contravariant indices (+,-,1,2). Keep the two mixed entries distinct.
    v = k[2:] / k[0]
    return (M[2:, 2:] - np.outer(v, M[0, 2:]) - np.outer(M[2:, 0], v)
            + M[0, 0] * np.outer(v, v))


def operator(k):
    """Evaluate the actual six line terms on all pairs of LC basis vectors."""
    t = SimpleNamespace(K=k[0], mom=[(*(-k), 0), (*k, 0)], extra=True, lsq=0)
    out = np.zeros((4, 4))
    for c, a, b in pdf.gluonOpTerms(t, 0, 1):
        if a == b == pdf.LABEL:
            out += c * METRIC
        else:
            def lower(end):
                return [pdf.scalar(t, pdf.vec(e), end)[0] for e in np.eye(4)]
            out += c * np.outer(lower(a), lower(b))
    return out


def slash(v):
    # Avoid subtracting Cartesian components of order Q to recover O(1/Q).
    return sum(c * g for c, g in zip(METRIC @ v, GAMMA))


def check(Q, z, transverse):
    p = np.array([.8 * Q, 0., 0., 0.])
    kt = np.array(transverse)
    r = (1 - z) * p[0]
    spectator = np.array([r, kt @ kt / (2 * r), *(-kt)])
    k = p - spectator
    den = pdf.dot(k, k) ** 2
    M = 4 * (np.outer(spectator, p) + np.outer(p, spectator)
             - METRIC * pdf.dot(p, spectator)) / den
    trace = np.array([[sum(c * np.trace(slash(v) @ a @ slash(p) @ b)
                           for c, v in zip(spectator, np.eye(4)))
                       for b in GAMMA] for a in GAMMA]) / den
    op = operator(k)
    numeric = np.sum(op * trace)
    projected = k[0] * np.trace(project(M, k))
    plain = k[0] * np.trace(M[2:, 2:])
    ratio = projected / plain
    np.testing.assert_allclose(ratio, 1 + 2 * (1 - z) / z**2, rtol=1e-12)
    np.testing.assert_allclose(numeric, projected, rtol=1e-11)
    # Test the whole tensor, including the off-diagonal elements.
    E = np.eye(4)[2:]
    E[:, 0] = -kt / k[0]
    np.testing.assert_allclose(project(M, k), E @ trace @ E.T, atol=1e-10)
    np.testing.assert_allclose(op, k[0] * E.T @ E, atol=1e-11)
    for v in np.eye(4):
        np.testing.assert_allclose(project(np.outer(k, v), k), 0, atol=1e-12)
        np.testing.assert_allclose(project(np.outer(v, k), k), 0, atol=1e-12)
    M[0, :] = M[:, 0] = 0
    np.testing.assert_array_equal(project(M, k), M[2:, 2:])
    print(f'{Q:7g} {z:6g} {plain:14.7g} {projected:14.7g} {numeric.real:14.7g} {ratio:9.5f}')
    return abs(numeric - projected) / abs(projected)


if __name__ == '__main__':
    print('      Q      z      K tr(MT)     K tr(Mtilde)      B144        ratio')
    errors = [check(Q, z, kt) for Q in (10, 100, 10000)
              for z, kt in ((.25, (-.35, .72)), (.625, (.6, .3)), (.87, (.49, -.23)))]
    print(f'Maximum relative error {max(errors):.3g}')
