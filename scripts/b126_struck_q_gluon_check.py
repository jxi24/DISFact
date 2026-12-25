#!/usr/bin/env python3
"""B126: real cut of T_{T}Gamma for the struck graph when the photon momentum runs through the gluon.

Run: python3 -B scripts/b126_struck_q_gluon_check.py.  Transliterates only the kinematics of [GE.E15m2-6] (it does not run Lean).
Gluon momentum k = sigma*q + loop, sigma = qCoeff g.  Cut condition [GE.E15m2]: exact photon (mass m).  Factors and hard cut line
[GE.E15m6]: massless target (Term.factorTerm).  hat = True: option (B), the cut condition also uses the factor photon.  Functional Phi = 1; a common factor pi^2 is dropped.
"""
import math

PP, X, Q2 = 1.0, 0.3, 10.0

def photon(m):                                                  # [GE.3], [GE.3a]
    xn = 2 * X / (1 + math.sqrt(1 + 4 * X * X * m * m / Q2))
    return -xn * PP, Q2 / (2 * xn * PP)

def cuts(sigma, m, y, d, hat=False):
    """(real, both virtual) at k_hat^- = y P^-, |delta| = d; P_hat = (P^+, q^-, 0)."""
    q, qh = photon(m), photon(0.0)
    if hat: q = qh
    P = qh[1]; lm = y * P
    lm_ex = lm - sigma * (qh[1] - q[1])                          # minus component read by the exact cut condition
    kp = d * d / (2 * lm_ex) + sigma * (qh[0] - q[0])            # plus component of the gluon in the factors
    sp = d * d / (2 * (P - lm))                                  # hard cut line, on shell with the factor photon
    P2 = 2 * (kp + sp) * P                                       # P_hat^2, P_T = 0
    return 2 / (lm_ex * (P - lm)) / P2, -2 / (P * P * d * d), P2

if __name__ == "__main__":
    for hat, m, sigma in [(h, m, s) for h in (False, True) for m in (0.0, 1.0) for s in (0, 1, -1)]:
            print(f"cut condition with {'factor' if hat else 'exact'} photon, m = {m}, qCoeff g = {sigma:+d}")
            for d in (1e-1, 1e-2, 1e-3, 1e-4):
                r, v, p2 = cuts(sigma, m, 0.4, d, hat)
                print(f"   delta = {d:.0e}  P^2 = {p2:+.3e}  R = {r:+.3e}  V = {v:+.3e}  (R+V) delta^2 = {(r + v) * d * d:+.3e}")
