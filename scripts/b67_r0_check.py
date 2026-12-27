#!/usr/bin/env python3
"""B67 E.h2 h2l12/h2l13 (agent-p3-k2-eh2, 2026-12-20): the [GE.E30a] input is evaluated at r = 0
(loop u's 4-dim transverse momentum set to 0, l_T only in l_reg, l_reg^2 = -t), so the line
denominators have no cross term kappa . l_T with the subgraph's external transverse momentum kappa.
This reruns scripts/phaseT_{vertex,selfenergy}.py (Feynman gauge, d = 4) with and without the cross
term.  Result: with the cross term both are covariant (+1/2 gamma^mu, -1/2 p-slash); at r = 0 they
agree only at kappa = 0.  Self-energy at r = 0: -1/2 p-slash - 1/2 ((kappa^2/p+) gamma+ - kappa_T-slash)
(Lean: DISFact/Assembly/UVCatEarsCoeffR0.lean, seCoeffR0_integrated); vertex at r = 0: extra
-(kappa^2/(4 k+)) gamma+ in the mu = - component.
Run: python3 -I scripts/b67_r0_check.py"""
import os, sys, types
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from fractions import Fraction as Fr

def load(name, old, new):
    src = open(os.path.join(HERE, name)).read().split("if __name__ == '__main__':")[0]
    s = src.replace(old, new); assert old in src
    m = types.ModuleType(name); m.__dict__['__file__'] = os.path.join(HERE, name); exec(s, m.__dict__)
    return m

for tag, new in [('cross', None), ('r=0', True)]:
    V = load('phaseT_vertex.py', "bT2 = C(kap*kap) - L * S * (2*kap) + L * L",
             "bT2 = C(kap*kap) + L * L" if new else "bT2 = C(kap*kap) - L * S * (2*kap) + L * L")
    S = load('phaseT_selfenergy.py', "xT2 = C(kap * kap) - L * S * (2 * kap) + L * L",
             "xT2 = C(kap * kap) + L * L" if new else "xT2 = C(kap * kap) - L * S * (2 * kap) + L * L")
    for kap in (Fr(0), Fr(1, 2)):
        kin = dict(kp=Fr(2), km=Fr(-1, 3), kap=kap, Kp=Fr(1))
        dv = max(abs(V.integrated(kin, 4, mu).get(k, 0.0) - float(V.gamma_mu(mu).get(k, 0)) / 2)
                 for mu in '+-ep' for k in set(V.integrated(kin, 4, mu)) | set(V.gamma_mu(mu)))
        skin = dict(pp=Fr(1), pm=Fr(-3, 5), kap=kap)
        A = S.integrated(skin, 4); P = S.slash_vec(skin['pp'], skin['pm'], kap, 0)
        ds = max(abs(A.get(k, 0.0) + float(P.get(k, 0)) / 2) for k in set(A) | set(P))
        print(f"{tag:5s} kappa={kap}: |V - g^mu/2| = {dv:.4f}, |S + pslash/2| = {ds:.4f}")
