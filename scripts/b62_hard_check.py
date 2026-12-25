#!/usr/bin/env python3
"""Numeric cross-check of the Lean closed forms h5zq/h5zr/h5zt/h5zu (B62) at d = 4.
Run from the worktree root: python3 -B scripts/b62_hard_check.py
(1) generic: angle average of the explicit 4D chain with l_T = (0, lx, ly, 0) vs the Lean closed form
    (CDR l M l -> l_T^2/(d-2) (g^nu M g_nu - nP M nM - nM M nP), elimN reduction), metric + momenta mode;
(2) script: T0T1V(Lean) hard chain of scripts/b65_check_nc_lean.py (right Khat l y left X gamma+), ray
    average over (c, s) in {(1,0),(0,1),(-1,0),(0,-1)} (includes c = 0), vs the Lean form h5zt with
    b = l_long, beta = 1, f = X_long, phi = -1, l_T^2 = -1/u^2, photon metric part (script weights = -1/2 Lean).
"""
import sys, os, numpy as np
from contextlib import redirect_stdout
from io import StringIO
sys.path.insert(0, os.path.join(os.getcwd(), 'scripts'))
with redirect_stdout(StringIO()):
    import sympy as sp
    from b62_region_poles import g0, g1, g2, g3, gp, gm
G = [np.array(sp.N(m), dtype=complex) for m in (g0, g1, g2, g3)]
GP, GM = np.array(sp.N(gp), dtype=complex), np.array(sp.N(gm), dtype=complex)
eta = np.diag([1, -1, -1, -1]).astype(complex)
def S(v):  # gamma(v) = sum_mu v_mu gamma^mu (coefficient vector, as DiracModel4.gamma)
    return sum(v[m]*G[m] for m in range(4))
def mm(*Ms):
    r = np.eye(4, dtype=complex)
    for M in Ms: r = r @ M
    return r
nP, nM = np.array([1, 0, 0, 1], complex), np.array([.5, 0, 0, -.5], complex)
d = 4.0
rng = np.random.default_rng(1)
def rv(): return rng.normal(size=4) + 1j*rng.normal(size=4)
ok = True
def check(x, y, msg):
    global ok
    e = np.max(np.abs(x - y)) / max(1.0, np.max(np.abs(y)))
    ok = ok and e < 1e-9
    print(('   ok  ' if e < 1e-9 else '   FAIL ') + f'{msg}: rel.err {e:.2e}')
def lT_vec(r, th):  # coefficient (covariant) vector of the transverse l, contravariant (0, r cos, r sin, 0)
    return np.array([0, -r*np.cos(th), -r*np.sin(th), 0], complex)
ANG = [0, np.pi/2, np.pi, 3*np.pi/2]
def lean_metric(a, b, e, f, g, c0, c3, lsq):  # h5zq
    A, B, E, F, Gg, P_, M_ = S(a), S(b), S(e), S(f), S(g), S(nP), S(nM)
    x0 = 2*mm(E, A, B, F, Gg) - 2*mm(B, A, E, F, Gg) + (2-d)*mm(A, B, E, F, Gg)
    x2 = (2*(d-2)*mm(E, A, Gg) + (d-2)*(d-4)*mm(A, E, Gg) - 2*mm(E, A, P_, M_, Gg) + 2*mm(P_, A, E, M_, Gg)
          + (d-2)*mm(A, P_, E, M_, Gg) - 2*mm(E, A, M_, P_, Gg) + 2*mm(M_, A, E, P_, Gg) + (d-2)*mm(A, M_, E, P_, Gg))
    return c0*x0 + lsq*c3/(d-2)*x2
def lean_momenta(P, a, b, e, f, g, c0, c3, lsq):  # h5zr
    Pp, A, B, E, F, Gg, P_, M_ = S(P), S(a), S(b), S(e), S(f), S(g), S(nP), S(nM)
    x2 = 2*mm(Pp, A, Pp, E, Gg) + (d-2)*mm(Pp, A, E, Pp, Gg) - mm(Pp, A, P_, E, Pp, M_, Gg) - mm(Pp, A, M_, E, Pp, P_, Gg)
    return c0*mm(Pp, A, B, E, Pp, F, Gg) + lsq*c3/(d-2)*x2
def metric(X):  # gamma^mu X gamma_mu
    return sum(eta[m, m]*G[m] @ X @ G[m] for m in range(4))
print('1. generic closed forms vs explicit 4D chain, angle-averaged')
for trial in range(3):
    a, b, e, f, g, P = rv(), rv(), rv(), rv(), rv(), rv()
    beta, phi, r = rng.normal(), rng.normal(), abs(rng.normal())+.3
    lsq = -r**2
    avgM = sum(metric(S(a) @ S(b + beta*lT_vec(r, t)) @ S(e)) @ S(f + phi*lT_vec(r, t)) @ S(g) for t in ANG)/4
    avgP = sum(mm(S(P), S(a), S(b + beta*lT_vec(r, t)), S(e), S(P), S(f + phi*lT_vec(r, t)), S(g)) for t in ANG)/4
    check(avgM, lean_metric(a, b, e, f, g, 1, beta*phi, lsq), f'h5zq metric, trial {trial}')
    check(avgP, lean_momenta(P, a, b, e, f, g, 1, beta*phi, lsq), f'h5zr momenta, trial {trial}')
print('2. script T0T1V(Lean) hard chain (b65_check_nc_lean.py) vs h5zt, ray-averaged incl. c = 0')
def cv(v):  # script light-cone (v+, v-, x, y) -> coefficient vector with S(cv(v)) = sl(v)
    v = [complex(x) for x in v]
    return np.array([(v[0]+v[1])/np.sqrt(2), -v[2], -v[3], (v[1]-v[0])/np.sqrt(2)])
for plus, u, et in [(0.3, 0.7, 0.2), (0.6, 1.3, 0.05)]:
    Khat, hat = (0, 1.25, 0, 0), (1, 0, 0, 0)
    pole = -(u**-2 - 1j*et)/(2*(1-plus))
    lL = (plus, pole, 0, 0)
    XL = tuple(h - l for h, l in zip(hat, lL))
    y = (-plus, 1.25, 0, 0)
    tot = 0
    for cc, ss in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
        loop = (plus, pole, cc/u, ss/u)
        X = tuple(h - l for h, l in zip(hat, loop))
        tot = tot + metric(S(cv(Khat)) @ S(cv(loop)) @ S(cv(y))) @ S(cv(X)) @ GP
    tot = tot/4
    # Lean: a = Khat (L7), b = l (V4, l_T coefficient 1), e = y (L5), f = X (L2, l_T coefficient -1), g = gamma+
    lean = lean_metric(cv(Khat), cv(lL), cv(y), cv(XL), np.linalg.lstsq(np.array([g.flatten() for g in G]).T, GP.flatten(), rcond=None)[0], 1, -1, -u**-2)
    check(tot, lean, f'plus={plus}, u={u}')
print('VERDICT:', 'PASS' if ok else 'FAIL')
