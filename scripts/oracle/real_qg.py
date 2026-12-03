"""Oracle: one-loop partonic F2 for a quark target in phase C, and the MS-bar C_{2,q}^{(1)} (tests only).

Assembles, in Mellin moments M[f](N) = int_0^1 z^(N-1) f(z) dz, exactly in eps:
  * real emission gamma* q -> q g: d-dim traces (dirac_d), -g gluon polarization sum, E2 sphere
    phase space (l+ = y K+, |l_T|^2 = shat y(1-y), shat = Q^2(1-z)/z), y- and z-Beta functions;
  * virtual: Born x 2 F_V with the phase-C vertex form factor (vertex_lf.py, Lean G.37.V7);
  * counterterms/LSZ: ctCurrent (+delta1 per side) and -1/2 delta2 per on-shell leg cancel
    (Ward, delta1 = delta2), so the bare vertex is used.
Projectors (Q9, d dims, massless target p): with Wg = -g_{mu nu}W^{mu nu}, Wpp = p_mu p_nu W^{mu nu},
  F_L = 8 z^3/Q^2 Wpp,  F2 = (2 z Wg + (d-1) F_L)/(d-2).
Normalization: W^{mu nu} = (1/4pi) sum |M|^2 dPhi (spin average 1/2, colour average), coupling
g0^2 = (4pi)^2 a_s mu^{2eps}/S_eps (Q3), e_q = 1.  Born check: F2^(0)/z = delta(1-z).

Check: c^(1)(N) := M[F2^(1)/z](N) + K(N) S_eps/eps must be finite for the pole coefficient K(N)
of the MS-bar collinear counterterm (the renormalized partonic PDF), and K(N) must be
-M[P_qq](N) with P_qq = 2 C_F [(1+z^2)/(1-z)]_+ (coefficient of a_s, d f/d ln mu^2 = a_s P ⊗ f
normalization: P_qq^{(0)} in a_s units is 4 C_F[...]_+ /2 per ln mu^2; see printout).
The finite part is compared with the textbook MS-bar coefficient function (ESW eq. (4.80),
times 2 for a_s = alpha_s/4pi):
  c2q = C_F[4(ln(1-z)/(1-z))_+ - 3/(1-z)_+ - 2(1+z)ln(1-z) - 2(1+z^2)/(1-z) ln z + 6 + 4z
            - (9 + 4 zeta2) delta(1-z)].
"""
import sympy as sp
from dirac_d import trace, dot, d

eps = sp.Symbol('epsilon')
y, z = sp.symbols('y z', positive=True)
Q2 = sp.Integer(1)            # Q^2 = mu^2 = 1
CF = sp.Rational(4, 3)
dd = 4 - 2 * eps
n = dd - 2
Seps = (4 * sp.pi) ** eps / sp.gamma(1 - eps)
g02 = (4 * sp.pi) ** 2           # times a_s mu^{2eps} (Q3 amended, B20 (a))

# --- traces ---------------------------------------------------------------------------
P = {'K': 1, 'l': -1}        # final quark p' = K - l
t = sp.Symbol('t')
sh = sp.Symbol('sh')
A = [  # amplitude: [gamma^mu (p-l) gamma_nu]/t + [gamma_nu K gamma^mu]/sh
    ([('i', 'm'), {'p': 1, 'l': -1}, ('i', 'n')], 1 / t),
    ([('i', 'n'), 'K', ('i', 'm')], 1 / sh),
]
Abar = [  # conjugate with indices r (photon) and s (gluon)
    ([('i', 's'), {'p': 1, 'l': -1}, ('i', 'r')], 1 / t),
    ([('i', 'r'), 'K', ('i', 's')], 1 / sh),
]


def L(proj):
    """sum over gluon pol (-g_{ns}) and photon projection proj on (m, r)."""
    tot = 0
    for a, ca in A:
        for b, cb in Abar:
            if proj == 'g':   # -g_{mr}: rename r->m, s->n ; two minus signs from -g -g
                bb = [(('i', 'm') if x == ('i', 'r') else ('i', 'n') if x == ('i', 's') else x)
                      for x in b]
                tot += ca * cb * trace([P] + a + ['p'] + bb)          # (-1)(-1) = +1
            else:             # p_m p_r: replace photon indices by slashed p; gluon -g
                aa = ['p' if x == ('i', 'm') else x for x in a]
                bb = [('i', 'n') if x == ('i', 's') else ('p' if x == ('i', 'r') else x)
                      for x in b]
                tot += -ca * cb * trace([P] + aa + ['p'] + bb)
    return sp.expand(tot)


subs = {dot('p', 'p'): 0, dot('l', 'l'): 0, dot('K', 'K'): sh,
        dot('K', 'p'): Q2 / (2 * z), dot('K', 'l'): sh / 2, dot('l', 'p'): Q2 * (1 - y) / (2 * z)}
shat = Q2 * (1 - z) / z
tt = -Q2 * (1 - y) / z
Lg = sp.simplify(L('g').subs(subs).subs({t: tt, sh: shat}).subs(d, dd))
Lp = sp.simplify(L('p').subs(subs).subs({t: tt, sh: shat}).subs(d, dd))
print('L_g =', sp.factor(Lg))
print('L_pp =', sp.factor(Lp))

# phase space: (2pi)^{2-d} pi^{1-eps}/(2 Gamma(1-eps)) int_0^1 dy (shat y(1-y))^{-eps}
PSpref = (2 * sp.pi) ** (2 - dd) * sp.pi ** (1 - eps) / (2 * sp.gamma(1 - eps))
Wpref = sp.Rational(1, 2) / (4 * sp.pi) * CF * g02 * PSpref    # 1/(4pi) * spin avg * colour


def beta2(expr):
    """int_0^1 dy int_0^1 dz of sum c y^a (1-y)^b z^c (1-z)^e: products of Beta functions.
    expr is a polynomial in y, z, 1/(1-y), 1/(1-z), 1/z multiplied by y^A (1-y)^B z^C (1-z)^E."""
    raise NotImplementedError


def moment(Lproj, N):
    """M[(W proj)/z^k ...] helper: returns exact int dz z^(N-1) int dy ... ."""
    raise NotImplementedError


# Represent integrand as polynomial in u=1/(1-y), v=1/(1-z), w=1/z, y, z times the eps powers.
u, v, w = sp.symbols('u v w')


def to_poly(expr):
    e = sp.together(expr)
    num, den = sp.fraction(e)
    den = sp.factor(den)
    inv = sp.Integer(1)
    for f in sp.Mul.make_args(den):
        base, ex = f.as_base_exp()
        if base == z:
            inv *= w ** ex
        elif sp.simplify(base - (1 - z)) == 0 or sp.simplify(base - (z - 1)) == 0:
            inv *= v ** ex * (1 if sp.simplify(base - (1 - z)) == 0 else (-1) ** ex)
        elif sp.simplify(base - (1 - y)) == 0 or sp.simplify(base - (y - 1)) == 0:
            inv *= u ** ex * (1 if sp.simplify(base - (1 - y)) == 0 else (-1) ** ex)
        elif base == y:
            raise ValueError('1/y')
        elif not base.has(y) and not base.has(z):
            inv /= f
        else:
            raise ValueError(base)
    return sp.Poly(sp.expand(num * inv), y, z, u, v, w)


def integrate_monomials(poly, Ay, By, Cz, Ez):
    """int_0^1 dy dz sum c y^i z^j (1-y)^{-k} (1-z)^{-l} z^{-m} * y^Ay (1-y)^By z^Cz (1-z)^Ez."""
    tot = 0
    for (i, j, k, l, m), c in poly.terms():
        a, b = Ay + i, By - k
        cz, ez = Cz + j - m, Ez - l
        tot += c * sp.gamma(a + 1) * sp.gamma(b + 1) / sp.gamma(a + b + 2) \
            * sp.gamma(cz + 1) * sp.gamma(ez + 1) / sp.gamma(cz + ez + 2)
    return tot


def F2_over_z_moment(N):
    # W_g, W_pp as functions of y,z (per a_s), without the (shat y(1-y))^{-eps}
    Fl = 8 * z ** 3 / Q2 * Wpref * Lp
    F2 = (2 * z * Wpref * Lg + (dd - 1) * Fl) / (dd - 2)
    integrand = F2 / z * z ** (N - 1)
    poly = to_poly(sp.simplify(integrand))
    # (shat y (1-y))^{-eps} = z^eps (1-z)^{-eps} y^{-eps} (1-y)^{-eps}
    return integrate_monomials(poly, -eps, -eps, eps, -eps)


# virtual: 2 F_V delta(1-z)  -> moment 2 F_V
FV = -CF * (4 * sp.pi) ** eps * sp.gamma(1 - eps) ** 2 * sp.gamma(1 + eps) / sp.gamma(1 - 2 * eps) \
    * (2 - eps + 2 * eps ** 2) / (eps ** 2 * (1 - 2 * eps))

zeta2 = sp.pi ** 2 / 6


def textbook_moment(N):
    """Moment of c2q (a_s = alpha_s/4pi normalization), by numerical quadrature (mpmath)."""
    import mpmath as mp
    mp.mp.dps = 30
    cf = mp.mpf(4) / 3
    plus1 = mp.quad(lambda t: (t ** (N - 1) - 1) * mp.log(1 - t) / (1 - t), [0, 1])
    plus0 = mp.quad(lambda t: (t ** (N - 1) - 1) / (1 - t), [0, 1])
    reg = mp.quad(lambda t: t ** (N - 1) * (-2 * (1 + t) * mp.log(1 - t)
                                           - 2 * (1 + t ** 2) / (1 - t) * mp.log(t) + 6 + 4 * t),
                  [0, 1])
    return cf * (4 * plus1 - 3 * plus0 + reg - (9 + 4 * mp.zeta(2)))


def Pqq_moment(N):
    zz = sp.Symbol('zz', positive=True)
    return 2 * CF * sp.integrate((zz ** (N - 1) - 1) * (1 + zz ** 2) / (1 - zz), (zz, 0, 1))


ok = True
for N in (2, 3):
    R = F2_over_z_moment(N)
    tot = R + 2 * FV
    ser = sp.series(tot, eps, 0, 1).removeO()
    PN = Pqq_moment(N)
    tb = sp.Float(str(textbook_moment(N)), 25)
    res = {}
    # (a) Z^(1) = S_eps x pure pole (Q8 as decided); (b) Z^(1) = pure pole (Q3 coupling already
    #     carries 1/S_eps). Renormalized partonic PDF f^(1) = Z^(1) = -(S_eps or 1) P/eps.
    for name, fac in (('S_eps x pole (Q8)', Seps), ('pure pole', sp.Integer(1))):
        cser = ser + sp.series(fac / eps * PN, eps, 0, 1).removeO()
        c_poles = [complex(sp.N(cser.coeff(eps, k), 20)) for k in (-2, -1)]
        c_fin = sp.N(cser.coeff(eps, 0), 25)
        res[name] = c_fin
        print(f'N={N} [{name}]: c^(1) poles = {c_poles}, finite = {c_fin}, textbook = {tb}')
        assert all(abs(p) < 1e-15 for p in c_poles), 'poles do not cancel'
    diff = complex(res['S_eps x pole (Q8)'] - tb)
    expect = complex(sp.N((sp.log(4 * sp.pi) - sp.EulerGamma) * PN, 25))
    print(f'      (Q8 reading) - textbook = {diff.real:.15f};  (ln 4pi - gamma_E) P(N) = {expect.real:.15f}')
    ok = ok and abs(diff) < 1e-12   # Q3 amended (B20 (a)): S_eps x pole reproduces the textbook
print('real-emission oracle', 'passed' if ok else 'FAILED')
print('(B20 (a): with g0 = mu^eps Z_g g and Z^(1) = S_eps x pole, C2q^(1) equals the textbook)')
