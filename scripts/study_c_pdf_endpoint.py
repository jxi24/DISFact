#!/usr/bin/env python3
"""[P5.V], clause FiniteFor.pdf_finite at k = 2, xi = 1, for a target whose tree density f0 is constant on (0, 1]
(spacelikeQuarkTarget: the support test is k^+ <= P^+, the amplitude does not depend on k^+).
Run: python3 -I scripts/study_c_pdf_endpoint.py     (numpy, a few seconds)
Closed forms in eps of the quark PDF graphs, as in scripts/b102_limit_and_loops.py part 3 (eta -> 0 at Re eps < 0, then continued):
Wilson real + virtual, both sides, rung, operator field counterterm -1/(2 eps).  Units: common factor and C_F dropped, -k^2 = V.
The k-integral over the witness (weights psi(k^-)^2 exp(-2|k^-| - 2 k_T^2)) is done for the factor V^(-eps) at k^+ = xi.
Not run: the Lean evaluator."""
import math
import numpy as np
gx, gw = np.polynomial.legendre.leggauss(400); gx = (gx + 1) / 2; gw = gw / 2
def Gm(z):                                   # Gamma for real non-integer z
    return math.gamma(z)
def B(a, b): return Gm(a) * Gm(b) / Gm(a + b)

def Vavg(e, xi):                             # < V^(-e) > with V = 2 xi |k^-| + k_T^2, normalized
    u = -np.log(gx); u = np.concatenate([gx, 1 + u]); wu = np.concatenate([gw * np.minimum(1, gx) ** 2 * np.exp(-2 * gx), gw / gx * np.exp(-2 * u[400:])])
    t = -np.log(gx) / 2; wt = gw / 2
    V = 2 * xi * u[:, None] + t[None, :]; W = wu[:, None] * wt[None, :]
    return float((W * V ** (-e)).sum() / W.sum())

def terms(xi, e, real=True):
    """returns (Wilson virtual, Wilson real, rung) with f0 = 1 on (0, 1]; y = 1 - z, 0 < y < 1 - xi for real cuts"""
    v = -2 * B(2 - e, -e)
    r = rung = 0.0
    if real and xi < 1:                      # int_0^{1-xi} y^(-1-e) z^(-e) dy: subtract at y = 0, continue the rest
        Y = 1 - xi; y = Y * gx; z = 1 - y
        r = 2 * (float((gw * Y * y ** (-1 - e) * (z ** (-e) - 1)).sum()) + Y ** (-e) / (-e))
        rung = float((gw * Y * y ** (1 - e) * z ** (-e - 1)).sum())
    c = Gm(e) * Vavg(e, xi)
    return c * v, c * r, c * rung

def bare(xi, e, **k): return sum(terms(xi, e, **k)) - 1 / (2 * e)

if __name__ == "__main__":
    es = [-1e-2, -1e-3, -1e-4, 1e-4, 1e-3]
    print("eps, eps*bare(xi), eps^2*bare(xi)")
    for xi in (0.3, 0.7, 0.99, 1.0):
        print(f" xi = {xi}: eps*bare   " + " ".join(f"{e*bare(xi,e):12.4f}" for e in es))
        print(f"            eps^2*bare " + " ".join(f"{e*e*bare(xi,e):12.4f}" for e in es))
        if xi < 1:                           # [(1+z^2)/(1-z)]_+ on f0 = 1: int_xi^1 (1+z^2)/z dz - int_0^xi (1+z^2)/(1-z) dz
            z = xi + (1 - xi) * gx; u = xi * gx
            want = float((gw * (1 - xi) * (1 + z * z) / z).sum() - (gw * xi * (1 + u * u) / (1 - u)).sum())
            got = .5 * (es[2] * bare(xi, es[2]) + es[3] * bare(xi, es[3])); print(f"            [(1+z^2)/(1-z)]_+ x f0 = {want:.5f}, found {got:.5f}"); assert abs(got - want) < 1e-3
    print("control: xi = 0.7 without the real graphs: eps^2*bare", " ".join(f"{e*e*bare(.7,e,real=False):.4f}" for e in es))
    print("conv(Z1, f0)(1) = delta part * f0(1) + finite: a single pole; it cannot cancel eps^-2.")
