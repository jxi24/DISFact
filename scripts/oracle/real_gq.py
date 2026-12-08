"""Oracle: one-loop partonic F2 for a gluon target (gamma* g -> q qbar), phase C, and the MS-bar
C_{2,g}^{(1)} (tests only). Same pipeline as real_qg.py:
  * d-dim traces, -g gluon polarization sum averaged over d-2 = 2(1-eps) polarizations (CDR, Q7,
    Q-G6 (a)); colour T_R = 1/2; one quark flavour with e_q = 1 (quark and antiquark both struck);
  * E2 sphere phase space, y- and z-Beta functions, Mellin moments N = 2, 3, exact in eps;
  * no virtual graphs at this order; collinear subtraction f^(1)_{q/g} = f^(1)_{qbar/g} =
    -S_eps P_qg/eps with P_qg = 2 T_R (z^2 + (1-z)^2) (a_s, d/d ln mu^2; Q-H3 sign);
  * coupling g0^2 = (4pi)^2 a_s mu^{2eps} (Q3 amended, B20 (a)).
Textbook (ESW (4.80)-(4.81), F2/x = sum e_q^2 [... + (alpha_s/2pi) 2 C_g (x) g], times 2 for a_s):
  per flavour, c2g = 2 * 2 * T_R [ (z^2+(1-z)^2) ln((1-z)/z) - 1 + 8 z (1-z) ].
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
u_ = sp.Symbol('u_')
# quark l (u-bar), antiquark p' = K - l (v); incoming gluon p (index n), photon q = K - p (index m)
# amplitude: ubar(l) [gamma^m (l - q) gamma^n / u + gamma^n (l - p) gamma^m / t] v(p')
A = [
    ([('i', 'm'), {'l': 1, 'K': -1, 'p': 1}, ('i', 'n')], 1 / u_),
    ([('i', 'n'), {'l': 1, 'p': -1}, ('i', 'm')], 1 / t),
]
Abar = [
    ([('i', 's'), {'l': 1, 'K': -1, 'p': 1}, ('i', 'r')], 1 / u_),
    ([('i', 'r'), {'l': 1, 'p': -1}, ('i', 's')], 1 / t),
]


def L(proj, antiquark_cut_sign=1, closed_trace_sign=1):
    """sum over gluon pol (-g_{ns}) and photon projection proj on (m, r)."""
    tot = 0
    antiquark_slash = {v: antiquark_cut_sign * c for v, c in P.items()}
    for a, ca in A:
        for b, cb in Abar:
            if proj == 'g':   # -g_{mr}: rename r->m, s->n ; two minus signs from -g -g
                bb = [(('i', 'm') if x == ('i', 'r') else ('i', 'n') if x == ('i', 's') else x)
                      for x in b]
                tot += ca * cb * trace(['l'] + a + [antiquark_slash] + bb)
            else:             # p_m p_r: replace photon indices by slashed p; gluon -g
                aa = ['p' if x == ('i', 'm') else x for x in a]
                bb = [('i', 'n') if x == ('i', 's') else ('p' if x == ('i', 'r') else x)
                      for x in b]
                tot += -ca * cb * trace(['l'] + aa + [antiquark_slash] + bb)
    return sp.expand(closed_trace_sign * tot)


subs = {dot('p', 'p'): 0, dot('l', 'l'): 0, dot('K', 'K'): sh,
        dot('K', 'p'): Q2 / (2 * z), dot('K', 'l'): sh / 2, dot('l', 'p'): Q2 * (1 - y) / (2 * z)}
shat = Q2 * (1 - z) / z
tt = -Q2 * (1 - y) / z
uu = -Q2 * y / z
Lg = sp.simplify(L('g').subs(subs).subs({t: tt, sh: shat, u_: uu}).subs(d, dd))
Lp = sp.simplify(L('p').subs(subs).subs({t: tt, sh: shat, u_: uu}).subs(d, dd))
# B49: the positive spin-sum trace replaces the two compensating old signs.
for projection in ('g', 'p'):
    assert L(projection) == L(projection, antiquark_cut_sign=-1, closed_trace_sign=-1)
# The trace factors in Lean [G.37.G1] and [G.37.G3] entering [G.37.G9].
assert sp.simplify(Lg - 8 * (eps - 1) *
                   (2*y**2 - 2*y + 2*z**2 - 2*z + 1 - eps) / (y * (y - 1))) == 0
assert sp.simplify(Lp - 8 * (1 - z) / z) == 0
print('L_g =', sp.factor(Lg))
print('L_pp =', sp.factor(Lp))

# phase space: (2pi)^{2-d} pi^{1-eps}/(2 Gamma(1-eps)) int_0^1 dy (shat y(1-y))^{-eps}
PSpref = (2 * sp.pi) ** (2 - dd) * sp.pi ** (1 - eps) / (2 * sp.gamma(1 - eps))
TR = sp.Rational(1, 2)
Wpref = 1 / (2 * (1 - eps)) / (4 * sp.pi) * TR * g02 * PSpref   # 1/(4pi) * pol avg * colour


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
            inv *= sp.Symbol('iy') ** ex
        elif not base.has(y) and not base.has(z):
            inv /= f
        else:
            raise ValueError(base)
    return sp.Poly(sp.expand(num * inv), y, z, u, v, w, sp.Symbol('iy'))


def integrate_monomials(poly, Ay, By, Cz, Ez):
    """int_0^1 dy dz sum c y^i z^j (1-y)^{-k} (1-z)^{-l} z^{-m} * y^Ay (1-y)^By z^Cz (1-z)^Ez."""
    tot = 0
    for (i, j, k, l, m, iy), c in poly.terms():
        a, b = Ay + i - iy, By - k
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


def textbook_moment(N):
    import mpmath as mp
    mp.mp.dps = 30
    tr = mp.mpf(1) / 2
    val = mp.quad(lambda t: t ** (N - 1) * ((t ** 2 + (1 - t) ** 2) * mp.log((1 - t) / t)
                                           - 1 + 8 * t * (1 - t)), [0, 1])
    return 4 * tr * val


def Pqg_moment(N):
    zz = sp.Symbol('zz', positive=True)
    return 2 * TR * sp.integrate(zz ** (N - 1) * (zz ** 2 + (1 - zz) ** 2), (zz, 0, 1))


ok = True
for N in (2, 3):
    R = F2_over_z_moment(N)
    ser = sp.series(R, eps, 0, 1).removeO()
    PN = Pqg_moment(N)
    tb = sp.Float(str(textbook_moment(N)), 25)
    cser = ser + sp.series(2 * Seps / eps * PN, eps, 0, 1).removeO()
    c_poles = [complex(sp.N(cser.coeff(eps, k), 20)) for k in (-2, -1)]
    c_fin = sp.N(cser.coeff(eps, 0), 25)
    print(f'N={N}: poles of F^(1) = {[sp.nsimplify(sp.N(ser.coeff(eps, k), 20)) for k in (-2, -1)]}, '
          f'2 P_qg(N) = {2 * PN}')
    print(f'      c_g^(1)(N): poles = {c_poles}, finite = {c_fin}, textbook = {tb}')
    ok = ok and all(abs(p) < 1e-15 for p in c_poles) and abs(complex(c_fin - tb)) < 1e-12
print('gluon real-emission oracle', 'passed' if ok else 'FAILED')
assert ok
