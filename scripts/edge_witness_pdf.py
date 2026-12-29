#!/usr/bin/env python3
"""[P5.V], clause pdf_finite at k = 2: poles of the bare quark PDF near xi = 1 for three densities f0.
Run: python3 -I scripts/edge_witness_pdf.py     (numpy, a few seconds)
Closed forms of scripts/study_c_pdf_endpoint.py (Wilson real + virtual, rung, -1/(2 eps)); C_F and the common factor dropped.
Simplification: the average of V^(-eps), V = -k^2, is taken at k+ = xi also in the real graphs. The coefficients of 1/eps^2
and 1/eps do not depend on it once the double pole cancels. Not run: the Lean evaluator."""
import os
import types
import numpy as np
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "study_c_pdf_endpoint.py")
m = types.ModuleType("study_c"); exec(compile(open(path).read(), path, "exec"), m.__dict__)
gx, gw = m.gx, m.gw

def bare(xi, e, f):
    v = -2 * m.B(2 - e, -e) * f(xi); r = rung = 0.0
    if xi < 1:
        Y = 1 - xi; y = Y * gx; z = 1 - y; F = f(xi / z) / z
        r = 2 * (float((gw * Y * y ** (-1 - e) * (z ** (1 - e) * F - f(xi))).sum()) + f(xi) * Y ** (-e) / (-e))
        rung = float((gw * Y * y ** (1 - e) * z ** (-e) * F).sum())
    return float(m.Gm(e) * m.Vavg(e, xi) * (v + r + rung) - f(xi) / (2 * e))

DENS = (("constant, nonzero at 1 (present)", lambda t: 1.0 * (np.asarray(t) <= 1 + 1e-13)),
        ("constant, 0 at 1 (B135)", lambda t: 1.0 * (np.asarray(t) < 1 - 1e-15)),
        ("(1 - xi)^2 (proposed)", lambda t: np.maximum(0, 1 - np.asarray(t)) ** 2))
for name, f in DENS:
    for xi in (0.3, 0.9, 0.999, 1.0):
        d = [e * e * bare(xi, e, f) for e in (-1e-3, 1e-3)]
        s = 0.5 * (1e-4 * bare(xi, 1e-4, f) - 1e-4 * bare(xi, -1e-4, f))
        print(f"{name:34s} xi={xi:<6} eps^2*bare {d[0]:9.5f} {d[1]:9.5f}   eps*bare {s:10.5f}")
