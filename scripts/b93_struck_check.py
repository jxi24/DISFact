#!/usr/bin/env python3
"""B93 (A) / B94-2 design check (NOTES/design-struck-line.md). Standard library only.

It re-implements the residue rules [GE.11g] with explicit 4x4 Dirac matrices and the conventions of
[GE.E22], [GE.E23a], [GE.E14a] (it does not run the Lean evaluator). Checks:
 1. algebra: p s p = p^2 l + p (s^2 - l^2) (slashed), l = p - s; and p p p / p^2 -> p;
 2. local sum over cuts: real + 1/2 left + 1/2 right is bounded as l_T -> z p_T, both flow directions;
 3. UV: -(1/2) a per side for the coefficient of dl_T^2/l_T^2, against ctQuark -1/2 delta_2.
"""
import cmath, math, random

def mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def add(A, B): return [[A[i][j]+B[i][j] for j in range(4)] for i in range(4)]
def sc(c, A): return [[c*x for x in r] for r in A]
def tr(A): return sum(A[i][i] for i in range(4))
ONE = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
def block(a, b, c, d): return [list(a[0])+list(b[0]), list(a[1])+list(b[1]), list(c[0])+list(d[0]), list(c[1])+list(d[1])]
Z = [[0, 0], [0, 0]]; I2 = [[1, 0], [0, 1]]; mI2 = [[-1, 0], [0, -1]]
SIG = [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]
G = [block(I2, Z, Z, mI2)] + [block(Z, s, [[-x for x in r] for r in s], Z) for s in SIG]
MET = [1, -1, -1, -1]
def slash(p):
    M = sc(0, ONE)
    for m in range(4): M = add(M, sc(MET[m]*p[m], G[m]))
    return M
def dot(a, b): return sum(MET[m]*a[m]*b[m] for m in range(4))
def lc(pp, pm, t): return ((pp+pm)/math.sqrt(2), t[0], t[1], (pp-pm)/math.sqrt(2))
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def sand(M):  # gamma^a M gamma_a
    R = sc(0, ONE)
    for m in range(4): R = add(R, sc(MET[m], mul(mul(G[m], M), G[m])))
    return R
def onsh(pp, t): return lc(pp, (t[0]**2+t[1]**2)/(2*pp), t)

random.seed(3)
p = tuple(random.uniform(-2, 2) for _ in range(4)); s = tuple(random.uniform(-2, 2) for _ in range(4)); l = sub(p, s)
lhs = mul(mul(slash(p), slash(s)), slash(p))
rhs = add(sc(dot(p, p), slash(l)), sc(dot(s, s)-dot(l, l), slash(p)))
err = max(abs(lhs[i][j]-rhs[i][j]) for i in range(4) for j in range(4))
print(f"1. identity p s p = p^2 l + p(s^2-l^2): max error {err:.1e}")
assert err < 1e-12

g2 = 1.0; pp = 1.3; pT = (0.7, -0.4); z = 0.35
def B(P, sgn):
    """A smooth, non-trivial stand-in for the rest of the graph (depends on P, hence on k^-)."""
    return sc(1/(1+dot(P, P)*0.3), add(slash((1.0, 0.2, -0.3, 0.5)), mul(slash((0.3, 1, 0, 0.2)), G[3])))
def cuts(lT, sgn, right_closure):
    """sgn = +1: quark flow; -1: antiquark flow (flow momenta reversed)."""
    lp = z*pp; sp = (1-z)*pp; sT = (pT[0]-lT[0], pT[1]-lT[1])
    lv = onsh(lp, lT); sv = onsh(sp, sT); P = tuple(a+b for a, b in zip(lv, sv)); P2 = dot(P, P)
    # real cut: conjugate propagator, -i g; g^{ab} cut gluon numerator -1; Jacobian pi/l+ pi/s+
    ch = mul(mul(sc(-1j/P2, slash(tuple(sgn*x for x in P))), sand(slash(sv))), sc(1j/P2, slash(tuple(sgn*x for x in P))))
    real = (1j*-1j)*g2*-1*tr(mul(ch, B(P, sgn)))*math.pi**2/(lp*sp)
    # virtual cuts: p on shell, minus integral by the residue sum (damped, upper half plane)
    p0 = onsh(pp, pT); vir = 0
    for left in (True, False):
        cj = 1 if left else -1
        # left: poles l^2 = 0 below, s^2 = 0 above -> upper: s on shell; right: conjugated -> upper: l on shell
        if left == (not right_closure): on_s = True
        else: on_s = left
        if on_s:
            sv0 = onsh(sp, sT); l0 = sub(p0, sv0); den = dot(l0, l0); w = 2*math.pi*1j*cj/(-2*sp)/den
        else:
            l0 = onsh(lp, lT); s0 = sub(p0, l0); den = dot(s0, s0); w = -2*math.pi*1j*cj/(2*lp)/den
        # rules: cut -> sgn, prop -> +-i, num -> slash of the gluon flow momentum; vertices (+-i)^2, gluon -+i, quark +-i
        c = sgn*(1j*cj)*((1j*cj)**2)*(-1j*cj)*(1j*cj)*g2
        vir += 0.5*c*w*tr(mul(sand(slash(tuple(sgn*x for x in l0))), B(p0, sgn)))*math.pi/pp
    return real, vir, P2
print("2. l_T = z p_T + delta e: real, virtual (half per side), sum")
for sgn in (1, -1):
    prev = []
    for d in (1e-1, 1e-2, 1e-3, 1e-4):
        lT = (z*pT[0]+d*0.6, z*pT[1]+d*0.8)
        r, v, P2 = cuts(lT, sgn, False)
        prev.append(abs(r+v)); print(f"   flow {sgn:+d} delta {d:.0e}: {r.real: .5e} {v.real: .5e}  sum {(r+v).real: .5e}  delta*|sum| {d*abs(r+v):.2e}")
    # the odd 1/delta term is allowed (integrable); 1/delta^2 must cancel
    assert 1e-4**2*prev[-1] < 1e-3*1e-2**2*abs(cuts((z*pT[0]+6e-3, z*pT[1]+8e-3), sgn, False)[0])
print("3. plus component of the virtual integrand relative to the cut line, integrated over z")
R = 1e4; n = 2000; tot = 0
for i in range(n):
    zz = (i+.5)/n
    # -2 pi g^2 l^+/(l^+ s^+ P^2) (2 pi)^-4 x pi dl_T^2, P^2 = l_T^2/(z(1-z)), dl^+ = p^+ dz, per p^+
    tot += -2*math.pi*zz*pp*(zz*(1-zz))/(zz*(1-zz)*pp**2)*pp/pp*math.pi*pp/n/(2*math.pi)**4
a = 1/(16*math.pi**2)
print(f"   coefficient of dl_T^2/l_T^2: {tot/a:.6f} a (both sides), {tot/a/2:.6f} a per side; pole of int = 1/eps -> delta_2/2 per side")
assert abs(tot/a+1) < 1e-6
print("   ctQuark on the cut line: cut*(i c p)*(i) = -c p, half per graph -> -delta_2/2: cancels")
