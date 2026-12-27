"""E.h2 [h2m] numeric sanity check: Furry pairing of the two N2 labellings.

Gamma  = catEarsTriangleLeftFG (target leg h0 -> v3, h1 -> v4, fermion flow v1->v3->v4->v1),
Gamma' = Gamma.relabel 1 (swap h0 h1)  (h0 -> v4, h1 -> v3, same half-edge indices on the loop).
Lean conventions: Dirac representation slashM, slash(p) = p_mu gamma^mu (cvec lowers with eta),
quark line i pslash/(p^2 + i eta) (left side), vertex c*gamma^mu * t^a (row = outgoing quark),
gluon line -i g_{mu nu}/(k^2 + i eta), one closed fermion loop (-1) in both, colour sum, target amplitude
T(k0, mu, a; k1, nu, b) Bose symmetric ([G.29] exchange law, sign +1 for two gluons).
Momentum conservation at the triangle: k0 + k1 + q = 0, q_T = 0 in the DIS frame.
Claim: integrand_Gamma'(k, l) = - integrand_Gamma(k, phi(l)), phi = l -> -l (chord on 3-4)
or l -> -l + q (chord on 1-3); phi preserves l_T = 0 (the uvBarInput r = 0 atom) iff q_T = 0.
"""
import numpy as np
rng = np.random.default_rng(1)
I = 1j
eta = np.array([1, -1, -1, -1.0])
def slashM(v):
    return np.array([[v[0], 0, v[3], v[1] - I*v[2]], [0, v[0], v[1] + I*v[2], -v[3]],
                     [-v[3], -v[1] + I*v[2], -v[0], 0], [-v[1] - I*v[2], v[3], 0, -v[0]]])
basis = [np.eye(4)[m] for m in range(4)]
gam = [slashM(basis[m]) for m in range(4)]          # gamma^mu (basis slot = gamma^mu)
dot = lambda a, b: a @ (eta * b)
slash = lambda p: slashM(eta * p)
ieta = 1e-3
S = lambda p: (I / (dot(p, p) + I*ieta)) * slash(p)
lam = np.zeros((8, 3, 3), complex)
lam[0][0,1]=lam[0][1,0]=1; lam[1][0,1]=-I; lam[1][1,0]=I; lam[2][0,0]=1; lam[2][1,1]=-1
lam[3][0,2]=lam[3][2,0]=1; lam[4][0,2]=-I; lam[4][2,0]=I; lam[5][1,2]=lam[5][2,1]=1
lam[6][1,2]=-I; lam[6][2,1]=I; lam[7]=np.diag([1,1,-2])/np.sqrt(3)
t = lam / 2
gs, eq = 0.7, -0.3
Tamp = rng.normal(size=(4, 4, 8, 8)) + I*rng.normal(size=(4, 4, 8, 8))
Tamp = Tamp + Tamp.transpose(1, 0, 3, 2)               # Bose symmetric under (mu,a) <-> (nu,b)
eps_rho = rng.normal(size=4) + I*rng.normal(size=4)    # photon slot contraction
def gl(k):  # gluon line -i g_{mu nu}/(k^2 + i eta), returned as matrix in (mu, nu) lowered
    return -I * np.diag(eta) / (dot(k, k) + I*ieta)
def tri(kA, kB, pa, pb, pc, mA, aA, mB, aB):
    """flow v1 ->(pa) vA ->(pb) vB ->(pc) v1; leg kA at vA with (mA, aA), leg kB at vB."""
    V1 = sum(eps_rho[r] * gam[r] for r in range(4)) * (-I*eq)
    dirac = np.trace(V1 @ S(pc) @ (-I*gs*gam[mB]) @ S(pb) @ (-I*gs*gam[mA]) @ S(pa))
    col = np.trace(t[aB] @ t[aA])
    return -1 * dirac * col                             # one closed fermion loop
def integrand(k0, k1, mom, legs_swapped):
    """sum over gluon indices of T(k0,mu,a;k1,nu,b) * gluon lines * triangle."""
    G0, G1 = gl(k0), gl(k1)
    tot = 0
    for mu in range(4):
        for nu in range(4):
            for a in range(8):
                for b in range(8):
                    if legs_swapped:   # k1 at v3 (first after v1), k0 at v4
                        tr_ = tri(k1, k0, *mom, nu, b, mu, a)
                    else:
                        tr_ = tri(k0, k1, *mom, mu, a, nu, b)
                    tot += Tamp[mu, nu, a, b] * G0[mu, mu] * G1[nu, nu] * tr_
    return tot
def run(qT):
    k0 = rng.normal(size=4); k1 = rng.normal(size=4)
    q = -(k0 + k1)
    k1 = k1 + np.array([0, *(q[1:3] + 0), 0]) * 0      # keep general
    q = -(k0 + k1)
    if qT == 0:   # rotate into a frame with q_T = 0: put the transverse part of k0+k1 to zero
        k1[1:3] = -k0[1:3]; q = -(k0 + k1)
    l = rng.normal(size=4)
    out = {}
    # chord on edge 3-4 (pb = l): Gamma: pa = l - kA, pc = l + kB
    G  = lambda kA, kB, m: (m - kA, m, m + kB)
    lhs = integrand(k0, k1, G(k1, k0, l), True)
    rhs = integrand(k0, k1, G(k0, k1, -l), False)
    out['chord34 Gamma\'(l) + Gamma(-l)'] = (lhs, rhs, abs(lhs + rhs) / abs(lhs))
    # chord on edge 1-3 (pa = l): pb = l + kA, pc = l + kA + kB; mirror l -> -l + q
    H  = lambda kA, kB, m: (m, m + kA, m + kA + kB)
    lhs = integrand(k0, k1, H(k1, k0, l), True)
    rhs = integrand(k0, k1, H(k0, k1, -l + q), False)
    out['chord13 Gamma\'(l) + Gamma(-l+q)'] = (lhs, rhs, abs(lhs + rhs) / abs(lhs))
    # uvBarInput-style r = 0 atom on chord 1-3: set l_T = 0 in Gamma', compare with Gamma at l_T = 0
    l0 = l.copy(); l0[1:3] = 0
    m0 = -l0 + q; m0b = m0.copy(); m0b[1:3] = 0        # Gamma's own r = 0 atom at the mirrored point
    lhs = integrand(k0, k1, H(k1, k0, l0), True)
    rhs = integrand(k0, k1, H(k0, k1, m0b), False)
    out['chord13 r=0 atoms paired'] = (lhs, rhs, abs(lhs + rhs) / abs(lhs))
    return q, out
for qT in (0, 1):
    q, out = run(qT)
    print(f"q_T = {q[1:3]}")
    for k, (a, b, r) in out.items():
        print(f"  {k}: lhs={a:.6e} rhs={b:.6e} rel|lhs+rhs|={r:.2e}")
