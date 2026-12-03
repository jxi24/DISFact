"""Oracle: the one-loop quark vertex in phase C, light-front form (tests only).

Phase C kinematics (NOTES/report-agent-G-O1.md): k = (k+, 0, 0_T), K = k + q = (0, q-, 0_T),
2 k+ q- = Q^2, Feynman gauge, d = 4 - 2 eps. The vertex correction is Lambda^rho = F gamma^rho
between on-shell massless spinors; F is extracted as tr(K Lambda^rho k gamma_rho)/tr(K gamma^rho k gamma_rho).

Light-front evaluation (order l- -> l_T -> l+, decision (a) 2026-12-02):
  * l- by residues: close in the upper half plane on the (k-l)^2 pole (only pole there for 0<l+<k+);
  * l_T in n = d - 2 dimensions by the closed form of the radial products;
  * l+ = x k+ by Beta functions (the eps-continued endpoint integral, H.E2).
Coupling: coefficient of a_s = (g_s/4pi)^2 with g0^2 = g^2 mu^{2eps}/S_eps (Q3, helpers H.1, H.2).

Prints the x-integrand after the transverse integral (the integrand used in the Lean library) and
checks the result against the textbook massless form factor
  F = -C_F Gamma(1-eps) (mu^2/Q^2)^eps Gamma(1+eps)Gamma(1-eps)^2/Gamma(1-2eps) (2/eps^2+3/eps+8+O(eps))
(Ellis-Stirling-Webber (4.?) with (4pi)^eps/S_eps = Gamma(1-eps)).
"""
import sympy as sp
from dirac_d import trace, dot, d

eps = sp.Symbol('epsilon')
x, lT2, kp, qm, Q2, CF, mu2 = sp.symbols('x lT2 kp qm Q2 C_F mu2', positive=True)
lm = sp.Symbol('lm')

# numerator trace, gluon index m, photon index r
T = trace(['K', ('i', 'm'), {'K': 1, 'l': -1}, ('i', 'r'), {'k': 1, 'l': -1}, ('i', 'm'),
           'k', ('i', 'r')])
Tb = trace(['K', ('i', 'r'), 'k', ('i', 'r')])

lp = x * kp
subs = {dot('k', 'k'): 0, dot('K', 'K'): 0, dot('K', 'k'): kp * qm,
        dot('k', 'l'): kp * lm, dot('K', 'l'): qm * lp, dot('l', 'l'): 2 * lp * lm - lT2}
T = sp.expand(T.subs(subs))
Tb = sp.expand(Tb.subs(subs))
print('degree of numerator in l-:', sp.Poly(T, lm).degree())

D1 = 2 * lp * lm - lT2                       # l^2
D2 = -2 * (kp - lp) * lm - lT2               # (k-l)^2
D3 = -2 * lp * qm + 2 * lp * lm - lT2        # (K-l)^2
lm2 = sp.solve(D2, lm)[0]
res = sp.simplify((T / (D1 * D3)).subs(lm, lm2) / (-2 * (kp - lp)))   # residue at the D2 pole

# F / a_s = 2 pi (4 pi)^2 mu^{2eps}/S_eps C_F (2pi)^{-d} * kp * int dx int d^n l_T res/Tb
dd = 4 - 2 * eps
n = dd - 2
integrand = sp.factor(sp.simplify((res / Tb).subs(d, dd).subs(qm, Q2 / (2 * kp)) * kp))
print('x-, l_T-integrand (times 2pi i C, before d^n l_T):', integrand)

Delta = x * (1 - x) * Q2
# integrand = A/(lT2 + Delta) + B/(lT2 (lT2 + Delta))
Npoly = sp.Poly(sp.simplify(integrand * lT2 * (lT2 + Delta)), lT2)
assert Npoly.degree() <= 1
A = Npoly.coeff_monomial(lT2)
B = Npoly.coeff_monomial(1)
print('A =', sp.factor(A), '  B =', sp.factor(B))


def transverse(c, a, b):
    """c * int d^n l (l^2)^a (l^2+Delta)^{-b}, closed form (radial products, r = 0)."""
    h = n / 2
    return c * sp.pi ** h * sp.gamma(h + a) * sp.gamma(b - a - h) / (sp.gamma(h) * sp.gamma(b)) \
        * Delta ** (h + a - b)


terms = [(A, 0, 1), (B, -1, 1)]
xint = sp.simplify(sum(transverse(*t) for t in terms))
print('x-integrand after the transverse integral:', sp.simplify(xint))


pref = sp.pi ** (1 - eps) * sp.gamma(eps) * Q2 ** (-eps)
P = sp.simplify(sp.gammasimp(xint / (pref * x ** (-1 - eps) * (1 - x) ** (-eps))))
P = sp.expand(P)
print('x-integrand = pi^(1-eps) Gamma(eps) Q2^(-eps) x^(-1-eps) (1-x)^(-eps) * P(x),  P =', P)
assert not P.has(lT2)
Pp = sp.Poly(P, x)
# int_0^1 x^(j-1-eps) (1-x)^(-eps) dx = B(j - eps, 1 - eps)  (eps-continued, H.E2)
J = pref * sum(c * sp.gamma(m[0] - eps) * sp.gamma(1 - eps) / sp.gamma(m[0] + 1 - 2 * eps)
               for m, c in Pp.terms())
Seps = (4 * sp.pi) ** eps / sp.gamma(1 - eps)
F = 2 * sp.pi * (4 * sp.pi) ** 2 * mu2 ** eps / Seps * CF * (2 * sp.pi) ** (-dd) * sp.I * J
# the residue carries 2 pi i; F/a_s = -i g^2... see docstring: overall factor 2pi * i * (-i) = 2 pi
F = sp.simplify(F / sp.I)
Ftext = -CF * sp.gamma(1 - eps) * (mu2 / Q2) ** eps * sp.gamma(1 + eps) * sp.gamma(1 - eps) ** 2 \
    / sp.gamma(1 - 2 * eps) * (2 / eps ** 2 + 3 / eps + 8)
vals = {CF: sp.Rational(4, 3), mu2: 1, Q2: 1}
ser = sp.series((F - Ftext).subs(vals), eps, 0, 1).removeO()
print('F (exact in eps):', sp.simplify(F))
print('F - textbook, through O(eps^0):', sp.nsimplify(sp.simplify(ser)))
for k in range(-2, 1):
    ck = complex(sp.N(ser.coeff(eps, k), 30))
    assert abs(ck) < 1e-20, ('vertex oracle FAILED at eps^%d' % k, ck)
print('vertex oracle passed')
