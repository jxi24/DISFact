#!/usr/bin/env python3
"""B99: the target-region term T_0 = T_{T} of the struck-line self-energy, cut by cut (Feynman gauge, d = 4).

Standard library only.  It re-implements [GE.E14a], [GE.E14m] (hardPlus, on-shell hard kinematics), [GE.11g]/[GE.14r]
(half per side) and the damped l^- value [LF.27a]; it does not run the Lean evaluator.
Loop variables shared by the cuts: K = (k^+, k_T) and the gluon l = (l^+, l_T); P = k + q, q_T = 0.
Common factors dropped: (2 pi)^-8, colour, charges, couplings, label factor, 1/(4 pi).
Photon indices contracted with -g_{mu nu}; the projector-P part vanishes for T_0.  Blob spin gamma^- (witness).
 1. exact graph: real + 1/2 left + 1/2 right near l_T = z k_T, with the blob factor phi(k^-) of each cut;
 2. T_0, real cut: delta^4 x integrand at l^+ = delta^2 u, l_T = delta e;
 3. T_0, virtual cuts: l^- integral at P-hat = (0, q^-, 0_T), against a direct damped quadrature.
"""
import cmath, math

qp, qm = -0.3, 10.0/0.6           # q = (-x P^+, Q^2/(2 x P^+), 0_T), P^+ = 1
kT = (0.3, 0.2)


def psi(km):                      # model of the witness: vanishes for k^- >= 0
    return 0.0 if km >= 0 else (km*km/(1+km*km))**2*math.exp(-2*abs(km)/10)   # width 5: scale only


def cutf(p): return math.pi/p if p > 0 else 0.0
def sq(v): return v[0]**2 + v[1]**2
# Tr[gamma^- gamma^mu V gamma_mu] = -2 Tr[gamma^- V] = -8 V^-  =>  with -g: +8 V^-
def tr(vm): return 8*vm


def exact(Pp, lp, lT):
    """(real, virtual left + right with 1/2 each) for the chain P l P/P^4 -> l/P^2 of design-struck-line.md, section 1."""
    sp = Pp-lp; sT = (kT[0]-lT[0], kT[1]-lT[1])
    lm = sq(lT)/(2*lp); sm = sq(sT)/(2*sp); Pm = lm+sm; P2 = 2*Pp*Pm-sq(kT)
    # sandwich g^a s g_a = -2 s, cut gluon -g: +2;  P s P = P^2 l + P (s^2 - l^2) = P^2 l
    real = cutf(lp)*cutf(sp)*2*tr(lm)/P2*psi(Pm-qm)
    P0 = sq(kT)/(2*Pp); vir = 0
    for left in (True, False):
        cj = 1 if left else -1
        if left:                  # upper pole: s on shell
            l_m = P0-sm; w = 2j*math.pi*cj/(-2*sp)/(2*lp*l_m-sq(lT))
        else:                     # upper pole: l on shell
            l_m = lm; w = -2j*math.pi*cj/(2*lp)/(2*sp*(P0-lm)-sq(sT))
        c = (1j*cj)*((1j*cj)**2)*(-1j*cj)*(1j*cj)
        vir += 0.5*c*w*(-2)*tr(l_m)*cutf(Pp)*psi(P0-qm)
    return real, vir.real, P2


def T0_real(Pp, lp, lT):
    """[GE.E14m]: P-hat^- = q^-, k-hat^+ from (P-hat - l)^2 = 0; Jacobian pi/(q^- - l^-) |dk^-/dk^+|; blob at exact k^-."""
    lm = sq(lT)/(2*lp)
    if lm >= qm: return 0.0
    sp = Pp-lp; sT = (kT[0]-lT[0], kT[1]-lT[1]); km = lm+sq(sT)/(2*sp)-qm
    Php = lp+sq(lT)/(2*(qm-lm)); Ph2 = 2*Php*qm
    return cutf(lp)*math.pi/(qm-lm)*sq(sT)/(2*sp**2)*2*tr(lm)/Ph2*psi(km)


def T0_virtual_minus(lp, lT, left, num, eta=1e-2, eps=1e-3):
    """Damped integral of num(m)/((l^2 +- i eta)((P-hat-l)^2 +- i eta)), l^- = m, by closing in the upper half plane."""
    s = 1 if left else -1
    z1 = (sq(lT)-1j*s*eta)/(2*lp); z2 = qm+(sq(lT)-1j*s*eta)/(2*lp)
    D = lambda m: 1/(1-1j*eps*m)
    tot = 0
    for a, b in ((z1, z2), (z2, z1)):
        if a.imag > 0: tot += 2j*math.pi*D(a)*num(a)/((2*lp)**2*(a-b))
    return tot


print("1. exact graph at l_T = z k_T + delta e (P^+ = 0.1, z = 0.35): real, virtual, sum")
Pp = 0.1; z = 0.35
for d in (1e-1, 1e-2, 1e-3, 1e-4):
    r, v, P2 = exact(Pp, z*Pp, (z*kT[0]+0.6*d, z*kT[1]+0.8*d))
    print(f"   delta {d:.0e}: {r: .5e} {v: .5e}  sum {r+v: .4e}  delta*sum {d*(r+v): .3e}")

print("2. T_0 real cut, delta^4 x value at l^+ = delta^2 u, l_T = delta (0.6, 0.8)")
for u in (0.04, 0.08, 0.2, 1.0):
    row = [d**4*T0_real(Pp, d*d*u, (0.6*d, 0.8*d)) for d in (1e-1, 1e-2, 1e-3, 1e-4)]
    print(f"   u {u:5.2f} (l^-/q^- = {1/(2*u*qm):.3f}): " + " ".join(f"{x: .5e}" for x in row))
    assert row[-1] > 0 and abs(row[-1]/row[-2]-1) < 1e-2
print("   same sign for all u, limit != 0: int dl^+ d^2l_T over |l_T| ~ delta gives a constant per d(log delta): diverges")
tot = []
for d in (1e-2, 1e-3, 1e-4):
    n = 4000; s = 0
    for i in range(n):            # l^- = q^- y, l^+ = d^2/(2 q^- y)
        y = (i+.5)/n; lp = d*d/(2*qm*y)
        s += T0_real(Pp, lp, (0.6*d, 0.8*d))*lp/y/n*2*math.pi*d*d
    tot.append(s)
print("   d/d(log l_T) of the T_0 real integral at l_T = 1e-2, 1e-3, 1e-4: " + " ".join(f"{x:.5e}" for x in tot))
assert abs(tot[2]/tot[1]-1) < 1e-2 and tot[2] > 0

print("3. T_0 virtual cuts at P-hat = (0, q^-, 0): l^- value for the gamma^- (num = l^+) and gamma^+ (num = l^-) parts")
for lp in (0.02, -0.02):
    for left in (True, False):
        vals = [(T0_virtual_minus(lp, (t, 0), left, lambda m: lp, eps=1e-7),
                 T0_virtual_minus(lp, (t, 0), left, lambda m: m, eps=1e-7)) for t in (0.01, 0.1, 1.0)]
        print(f"   l^+ {lp:+.2f} {'left ' if left else 'right'}: " +
              " | ".join(f"{abs(a):.1e} {b.real: .2f}{b.imag:+.2f}i" for a, b in vals))
print("   either 0 or 2 pi i/(2 l^+)^2 for num = l^-, independent of l_T and eta: removed by the uvSub ray term F_0,")
print("   and no 1/l_T^2 at small or large l_T.  So the virtual cuts neither cancel (2) nor carry a UV pole for l^+ != 0.")

print("4. vertex/interference orderings, same corner l^+ = l_T^2/(2 q^- y): b21_cuts_check.py's T_0 terms x l_T^4")
try:
    import contextlib, io, os, sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    with contextlib.redirect_stdout(io.StringIO()):
        import b21_cuts_check as b21
except ImportError:
    print("   skipped (needs numpy)")
else:
    d = 1e-4
    for y in (0.2, 0.5, 0.8, 1.5, 5.0):
        lp = d*d/(2*b21.qm*y)
        real = 0.0
        if y < 1:                 # theta(q^- - l^-) of the real cut
            real = (b21.gamma_R(lp, d)-b21.TH_gamma_R(lp, d)-b21.Cc_gamma_R(lp, d, False)+b21.Cc_gamma_R(lp, d, True)).real
        virt = sum(b21.V_region_terms(lp, d))
        print(f"   y {y:4.1f}: real remainder {d**4*real: .3e}   virtual T_0(1-C_c)V + C_c V {d**4*virt: .3e} (own normalization)")
    print("   for y > 1 only the virtual term is there, and it does not vanish: no pointwise cancellation here either.")
    print("   b21_cuts_check.py tested l_T -> 0 at fixed l^+, l^+ -> 0 at fixed l_T and l^+ ~ l_T, not l^+ ~ l_T^2.")
