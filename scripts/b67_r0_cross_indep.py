"""B67 independent r = 0 cross-term check (one-loop self-energy and photon vertex, Feynman gauge).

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


def uv_coeff(num, dens, lplus, cov, lhp, D=2):
    """num: scalar numerator in lm, l1=L cos, l2=L sin. dens: vectors q_j, D_j = (q_j - l)^2.
    lhp: indices of poles in the lower half plane. Returns L^0 coeff of L^2 <I>."""
    l = (lplus, lm, L * sp.cos(th), L * sp.sin(th))
    Ds = []
    for q in dens:
        tr = (q[2] - l[2]) ** 2 + (q[3] - l[3]) ** 2 if cov else q[2] ** 2 + q[3] ** 2 + L ** 2
        Ds.append(sp.expand(2 * (q[0] - l[0]) * (q[1] - l[1]) - tr))
    res = 0
    for j in lhp:
        Dj = Ds[j]
        a = sp.diff(Dj, lm)
        pole = sp.solve(Dj, lm)[0]
        others = sp.Mul(*[Ds[k] for k in range(len(Ds)) if k != j])
        res += (-2 * sp.pi * I) * (num / (a * others)).subs(lm, pole)
    e = sp.together(res.subs(L, 1 / s) / s ** 2)
    ser = sp.series(e, s, 0, 1).removeO()
    c0 = sp.expand(ser).coeff(s, 0)
    return ang_avg(c0, D)


def self_energy(general_d=True):
    """Sigma numerator (2-d)(p/ - l/), components; p = (P, Pm, kappa, 0)."""
    p = (P, Pm, kap, 0)
    d = dT + 2 if general_d else 4
    D = dT if general_d else 2
    l1, l2 = L * sp.cos(th), L * sp.sin(th)
    # components of a/ : g+ -> a^-, g- -> a^+, g^i -> -a_i (coefficient of gamma^i)
    nums = {'g+': (2 - d) * (Pm - lm), 'g-': (2 - d) * (P - x * P), 'g1': -(2 - d) * (kap - l1),
            'g2': -(2 - d) * (0 - l2)}
    out = {}
    for c, n in nums.items():
        r = {}
        for cov in (True, False):
            r[cov] = sp.simplify(sp.integrate(sp.simplify(uv_coeff(n, [(0, 0, 0, 0), p], x * P, cov, [0], D) * P),
                                              (x, 0, 1)))
        out[c] = (r[True], r[False], sp.factor(sp.simplify(r[False] - r[True])))
    return out


if __name__ == '__main__':
    for c, (cv, r0, df) in self_energy().items():
        print('SE', c, ' cov:', cv, ' r0:', r0, ' r0-cov:', df)


def vertex(K, Km, Kp2, Kp2m, mus=('+', '-', '1', '2')):
    """Lambda^mu numerator gamma^nu (k'/-l/) gamma^mu (k/-l/) gamma_nu = -2 (k/-l/) g^mu (k'/-l/) (d = 4).
    k = (K, Km, kappa, 0) incoming quark, k' = (Kp2, Kp2m, kappa, 0) (photon q_T = 0), 0 < Kp2 < K.
    D1 = l^2, D2 = (k - l)^2, D3 = (k' - l)^2."""
    l1, l2 = L * sp.cos(th), L * sp.sin(th)
    k = (K, Km, kap, 0)
    kp = (Kp2, Kp2m, kap, 0)
    gmu = {'+': gp, '-': gm, '1': g1, '2': g2}
    out = {}
    for mu in mus:
        lv = (x, lm, l1, l2)  # l+ = x (absolute)
        M = -2 * sl([k[i] - lv[i] for i in range(4)]) * gmu[mu] * sl([kp[i] - lv[i] for i in range(4)])
        cps = comps(M)
        res = {}
        for c, n in cps.items():
            r = {}
            for cov in (True, False):
                a1 = uv_coeff(n, [(0, 0, 0, 0), k, kp], x, cov, [0])
                a2 = uv_coeff(n, [(0, 0, 0, 0), k, kp], x, cov, [0, 2])
                r[cov] = sp.simplify(sp.integrate(a1, (x, 0, Kp2)) + sp.integrate(a2, (x, Kp2, K)))
            res[c] = (r[True], sp.factor(sp.simplify(r[False] - r[True])))
        out[mu] = res
    return out



if __name__ == '__main__' and False:
    pass
# Vertex: run vertex(3, Km, 1, Kp2m) and vertex(5, Km, 2, Kp2m) (about 10 min each); results in B67
# "r = 0 cross-term check (independent)". V+S combinations: scripts/b67_r0_cross_combos.py (numpy).
