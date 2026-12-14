#!/usr/bin/env python3
"""B62 paper check (R.15a.3.p3, k = 2): regions and UV-pole structure of the region terms of the
virtual current-vertex graph V and the target-leg self-energy graph S (left copies).
Run: python3 -I scripts/b62_region_poles.py   (needs sympy)
Conventions as in GraphExpr: v-slash = g+ v- + g- v+ - gT.vT; n = (0,1,0), so n-slash = g+ and n.l = l+;
quark pair projection [GE.E10c]: H side g-/2, A side tr(.. g+/2 ..); K-gluon [GE.E10b]: l^mu n^nu/(n.l)
with the line's own momentum l at the hard end; collinear projection keeps the plus component [GE.9c];
hard kinematics [RG.11.d13]: khat = (-q+, 0, 0), Khat = khat + q = (0, q-, 0).  The chains are closed
with the current indices mu = nu = 1 (transverse), Born = tr(Khat g1 g- g1)/2 != 0.  d = 4 algebra:
only zero / nonzero and l-dependence statements are made (the d-dim factors do not change them).
l- integrals: residue at the lone gluon pole l- = (lT^2 - i eta)/(2 l+) (0 < l+ < k+), as in
scripts/phaseT_selfenergy.py."""
import itertools, sympy as sp

def regions(kind, side, lines, cut):
    V = list(kind); out = []
    def conn(X):
        X = set(X); seen = {min(X)}; ch = True
        while ch:
            ch = False
            for (a, b, f) in lines:
                if a in X and b in X and (a in seen) != (b in seen): seen |= {a, b}; ch = True
        return seen == X
    others = [v for v in V if kind[v] == 'v']
    for r in range(len(others) + 1):
        for S in itertools.combinations(others, r):
            A = {'t'} | set(S)
            if not conn(A) or not conn(set(V) - A): continue
            ok = True
            for s in 'LR':
                att = [l for l in lines if (l[0] in A) != (l[1] in A) and side[l[1] if l[0] in A else l[0]] == s]
                q = [l for l in att if l[2] == 'q']
                if not att or len(q) > 1 or any(frozenset(l[:2]) in cut for l in q): ok = False
            if ok: out.append(sorted(A))
    return out
print("1. regions (A sets) of V:", regions(dict(t='T', a='v', gL='p', b='v', gR='p'), dict(a='L', gL='L', b='L', gR='R'),
      [('t','a','q'), ('a','gL','q'), ('a','b','g'), ('gL','b','q'), ('b','gR','q'), ('gR','t','q')], {frozenset(('b','gR'))}))
print("   regions (A sets) of S:", regions(dict(t='T', c='v', d='v', gL='p', gR='p'), dict(c='L', d='L', gL='L', gR='R'),
      [('t','c','q'), ('c','d','q'), ('c','d','g'), ('d','gL','q'), ('gL','gR','q'), ('gR','t','q')], {frozenset(('gL','gR'))}))

I = sp.I
g0 = sp.diag(1, 1, -1, -1)
def blk(s): Z = sp.zeros(2); return sp.Matrix(sp.BlockMatrix([[Z, s], [-s, Z]]))
g1 = blk(sp.Matrix([[0,1],[1,0]])); g2 = blk(sp.Matrix([[0,-I],[I,0]])); g3 = blk(sp.Matrix([[1,0],[0,-1]]))
gp = (g0 + g3) / sp.sqrt(2); gm = (g0 - g3) / sp.sqrt(2)
def sl(v): return gp * v[1] + gm * v[0] - g1 * v[2] - g2 * v[3]
def dot(a, b): return a[0]*b[1] + a[1]*b[0] - a[2]*b[2] - a[3]*b[3]
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
lp, lm, eta, u, c, s = sp.symbols('lp lm eta u c s')
lam = 1 / u
l = (lp, lm, lam*c, lam*s); lhat = (lp, 0, 0, 0)
kp, km, k1, qm, kh = sp.Rational(3, 2), sp.Rational(-2, 5), sp.Rational(1, 3), sp.Rational(5, 4), sp.Integer(1)
k = (kp, km, k1, 0); khat = (kh, 0, 0, 0); q = (-kh, qm, 0, 0); Khat = (0, qm, 0, 0)
tr = lambda M: sp.expand(M.trace())
Born = tr(sl(Khat) * g1 * gm * g1) / 2
def res(e): return sp.together(e.subs(lm, (lam**2 - I*eta) / (2*lp)) / (2*lp))
def avg(p):   # angular average of a polynomial in c = cos, s = sin (c^2 + s^2 = 1)
    p = sp.Poly(sp.expand(p), c, s); tot = 0
    for (a, b), co in p.terms():
        if a % 2 or b % 2: continue
        tot += co * sp.gamma(sp.Rational(a+1, 2)) * sp.gamma(sp.Rational(b+1, 2)) / (sp.pi * sp.gamma(sp.Rational(a+b+2, 2)))
    return sp.simplify(tot)
def coeffs(e, n=3):
    e = sp.together(e.subs(s**2, 1 - c**2)); ser = sp.series(e, u, 0, n).removeO()
    return [sp.simplify(avg(ser.coeff(u, j))) for j in range(n)]
print("   Born scalar tr(Khat g1 g- g1)/2 =", Born)

# T0 S: H chain  Khat-slash g1 [khat-slash/(khat^2 + i eta)] g^a (khat - l)-slash g_a [g-/2] g1, loop 1/((khat-l)^2 l^2)
X = sub(khat, l)
n0 = tr(sl(Khat) * g1 * sl(khat) * (-2 * sl(X)) * gm * g1) / 2
print("2. T0S numerator =", sp.factor(n0), " (only l- enters; 2 l- denominators: [LF.20] needs degree <= 0)")
v0 = sp.simplify(res(n0 / (dot(X, X) + I*eta)).subs(s**2, 1 - c**2))
print("   gluon-residue value of the loop =", v0, "-> lam- and eta-independent, nonzero; the term is this times 1/(khat^2 + i eta) = 1/(i eta)")

# T1 S: K-gluon at d (l-slash, full l), A side tr(g+/2 (k-l)-slash g+ ...) = 2(k+ - l+) x Born-A, 1/(n.l) = 1/l+
n1 = tr(sl(Khat) * g1 * sl(khat) * sl(l) * gm * g1) / 2
print("3. T1S numerator =", sp.factor(n1))
A1 = 2*(kp - lp) / (lp * (dot(sub(k, l), sub(k, l)) + I*eta))
print("   [lam^0, lam^-1, lam^-2] of the gluon residue at eta = 0 (term = this x 1/(i eta)):",
      [sp.factor(x) for x in coeffs(res(n1 * A1).subs(eta, 0))])

# T1 V and T0 T1 V: H = Khat-slash l-slash (Khat - lhat)-slash g1 [g-/2] g1 / (Khat - lhat)^2
def t1v(kA):
    H = tr(sl(Khat) * sl(l) * sl(sub(Khat, lhat)) * g1 * gm * g1) / (2 * dot(sub(Khat, lhat), sub(Khat, lhat)))
    A = 2*(kA[0] - lp) / (lp * (dot(sub(kA, l), sub(kA, l)) + I*eta))
    return coeffs(res(H * A).subs(eta, 0))
cV = t1v(k); cW = t1v(khat)
print("4. T1V   [lam^0, lam^-1, lam^-2] =", [sp.factor(x) for x in cV])
print("   T0T1V [lam^0, lam^-1, lam^-2] =", [sp.factor(x) for x in cW])
print("   l+ A0(l+) at l+ -> 0 (Born units): T1V", sp.limit(lp*cV[2], lp, 0) / Born, ", T0T1V", sp.limit(lp*cW[2], lp, 0) / Born)
print("   T1V - T0T1V at l+ -> 0:", sp.limit(lp*(cV[2] - cW[2]), lp, 0))
