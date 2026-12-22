"""B87 check: the split angle average of the new [GE.E30a] is covariant (one-loop self-energy and vertex, Feynman gauge).

New [GE.E30a]: l_T (d-2 dims) = v (physical, 2 dims) + l_eps (d-4 dims), |v|^2 = L^2 (1-sig), l_eps^2 = L^2 sig,
v = L sqrt(1-sig) (cos th, sin th); average = (1/2pi) int dth, then G(0) - eps int_0^1 sig^(-1-eps) (G(sig) - G(0)) dsig.
Denominators keep the cross term -2 q_T.v (|l_T|^2 = L^2 exactly). Expected: equals the covariant result
(Lambda = i pi gamma^mu, Sigma = -i pi p/), i.e. the isotropic (d-2)-dim average, also at kappa != 0.
Derived from scripts/b67_r0_cross_indep.py (branch agent-p3-k2-eh2).

Independent of b67_r0_check.py. Light-front: a.b = a+ b- + a- b+ - aT.bT, gamma^pm = (g0 pm g3)/sqrt2.
At fixed l+ and l_T = L (cos th, sin th), l- is integrated by residues (no arc term; the arc term is
kappa- and l_T-independent, hence scaleless in l_T). UV coefficient C = [L^0 coefficient of
L^2 * <I>_theta] integrated over l+.  'cov' keeps the cross term (kappa - l)_T^2 in the
denominators, 'r0' uses kappa^2 + l^2 (GraphExpr sqD: p_phys^2 + c^2 l_reg^2).
Numerators: d = 4 explicit gamma matrices (leading-pole coefficient); the self-energy is also
done in general d (numerator (2-d)(p/ - l/)), with <l_i l_j> = delta_ij l^2/(d-2).
"""
import sympy as sp

I = sp.I
s2 = sp.sqrt(2)
g0 = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]])
sx = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.Matrix([[1, 0], [0, -1]])]


def gk(s):
    return sp.Matrix(sp.BlockMatrix([[sp.zeros(2), s], [-s, sp.zeros(2)]]))


g1, g2, g3 = [gk(s) for s in sx]
gp, gm = (g0 + g3) / s2, (g0 - g3) / s2


def sl(a):  # a = (plus, minus, t1, t2)
    return a[0] * gm + a[1] * gp - a[2] * g1 - a[3] * g2


def comps(M):
    return {'g+': sp.simplify((gm * M).trace() / 4), 'g-': sp.simplify((gp * M).trace() / 4),
            'g1': sp.simplify(-(g1 * M).trace() / 4), 'g2': sp.simplify(-(g2 * M).trace() / 4)}


def dot(a, b):
    return a[0] * b[1] + a[1] * b[0] - a[2] * b[2] - a[3] * b[3]


L, th, s, x = sp.symbols('L theta s x', positive=True)
lm = sp.Symbol('lm')
kap = sp.Symbol('kappa', positive=True)
P, Pm = sp.symbols('P Pm', positive=True)  # p+ and a generic p-  (p- symbolic, sign irrelevant)


dT = sp.Symbol('dT', positive=True)  # number of transverse dims d - 2


def ang_avg(c0, D):
    """<.>_theta with (l1, l2) = L (cos, sin) the first two components of a unit vector in D dims."""
    c0 = sp.expand(c0)
    cs, sn = sp.symbols('cs sn')
    c0 = sp.expand(c0.subs({sp.cos(th): cs, sp.sin(th): sn}))
    out = sp.S(0)
    for (a, b), cf in sp.Poly(c0, cs, sn).terms():
        if a % 2 or b % 2:
            continue
        out += cf * sp.gamma(D / 2) * sp.gamma(sp.Rational(a + 1, 2)) * sp.gamma(sp.Rational(b + 1, 2)) / (
            sp.pi * sp.gamma((D + a + b) / 2))
    return sp.simplify(sp.gammasimp(out))



eps = sp.Symbol('epsilon')
rr = sp.Symbol('r', positive=True)


def sig_moment(k, e):
    """<(1-sig)^k> under G(0) - e int_0^1 sig^(-1-e) (G(sig)-G(0)) dsig (closed form, Re e < 1)."""
    return sp.gamma(1 - e) * sp.gamma(k + 1) / sp.gamma(k + 1 - e)


def split_avg(c0, e):
    """c0 polynomial in r cos th, r sin th (r = |v|/L); r^2 = 1 - sig."""
    cs, sn = sp.symbols('cs sn')
    c0 = sp.expand(sp.expand(c0).subs({sp.cos(th): cs, sp.sin(th): sn}))
    out = sp.S(0)
    for (a, b, c), cf in sp.Poly(c0, cs, sn, rr).terms():
        if a % 2 or b % 2:
            continue
        assert c % 2 == 0
        phi = sp.gamma(sp.Rational(a + 1, 2)) * sp.gamma(sp.Rational(b + 1, 2)) / (sp.pi * sp.gamma(sp.Rational(a + b + 2, 2)))
        out += cf * phi * sig_moment(c // 2, e)
    return sp.simplify(sp.gammasimp(out))


def check_moments():
    """Split moments = isotropic S^(d-3) moments; regularized s-integral = closed form (numeric)."""
    import mpmath as mp
    for (a, b) in [(0, 0), (2, 0), (1, 1), (4, 0), (2, 2), (6, 0), (4, 2)]:
        cs, sn = sp.symbols('cs sn')
        lhs = split_avg((rr * sp.cos(th)) ** a * (rr * sp.sin(th)) ** b, eps)
        D = 2 - 2 * eps
        iso = 0 if (a % 2 or b % 2) else sp.gamma(D / 2) * sp.gamma(sp.Rational(a + 1, 2)) * sp.gamma(sp.Rational(b + 1, 2)) / (sp.pi * sp.gamma((D + a + b) / 2))
        print('moment', (a, b), 'split - iso =', sp.simplify(sp.gammasimp(lhs - iso)))
    for e in (-0.3, 0.4, 0.2 + 0.3j):
        for k in range(4):
            G = lambda s: (1 - s) ** k
            num = G(0) - e * mp.quad(lambda s: s ** (-1 - e) * (G(s) - G(0)), [0, 1])
            print('reg', e, k, complex(num) - complex(sp.N(sig_moment(k, e))))


def uv_coeff(num, dens, lplus, lhp, e):
    l = (lplus, lm, L * rr * sp.cos(th), L * rr * sp.sin(th))
    Ds = []
    for q in dens:
        tr = q[2] ** 2 + q[3] ** 2 - 2 * (q[2] * l[2] + q[3] * l[3]) + L ** 2
        Ds.append(sp.expand(2 * (q[0] - l[0]) * (q[1] - l[1]) - tr))
    res = 0
    for j in lhp:
        Dj = Ds[j]
        a = sp.diff(Dj, lm)
        pole = sp.solve(Dj, lm)[0]
        others = sp.Mul(*[Ds[k] for k in range(len(Ds)) if k != j])
        res += (-2 * sp.pi * I) * (num / (a * others)).subs(lm, pole)
    ee = sp.together(res.subs(L, 1 / s) / s ** 2)
    ser = sp.series(ee, s, 0, 1).removeO()
    return split_avg(sp.expand(ser).coeff(s, 0), e)


def self_energy():
    p = (P, Pm, kap, 0)
    d = 4 - 2 * eps
    l1, l2 = L * rr * sp.cos(th), L * rr * sp.sin(th)
    nums = {'g+': (2 - d) * (Pm - lm), 'g-': (2 - d) * (P - x * P), 'g1': -(2 - d) * (kap - l1),
            'g2': -(2 - d) * (0 - l2)}
    for c, n in nums.items():
        r = sp.simplify(sp.integrate(sp.simplify(uv_coeff(n, [(0, 0, 0, 0), p], x * P, [0], eps) * P), (x, 0, 1)))
        print('SE', c, 'split:', sp.factor(r), '  at eps=0:', sp.factor(sp.simplify(r.subs(eps, 0))))


def vertex(K, Kp2, mus=('+', '-', '1', '2')):
    Km, Kp2m = sp.symbols('Km Kp2m')
    l1, l2 = L * rr * sp.cos(th), L * rr * sp.sin(th)
    k = (K, Km, kap, 0)
    kp = (Kp2, Kp2m, kap, 0)
    gmu = {'+': gp, '-': gm, '1': g1, '2': g2}
    for mu in mus:
        lv = (x, lm, l1, l2)
        M = -2 * sl([k[i] - lv[i] for i in range(4)]) * gmu[mu] * sl([kp[i] - lv[i] for i in range(4)])
        for c, n in comps(M).items():
            a1 = uv_coeff(n, [(0, 0, 0, 0), k, kp], x, [0], 0)
            a2 = uv_coeff(n, [(0, 0, 0, 0), k, kp], x, [0, 2], 0)
            r = sp.simplify(sp.integrate(a1, (x, 0, Kp2)) + sp.integrate(a2, (x, Kp2, K)))
            print('V mu=' + mu, c, 'split (d=4):', r, flush=True)


if __name__ == '__main__':
    import sys
    check_moments()
    self_energy()
    if 'vertex' in sys.argv:
        vertex(3, 1)
