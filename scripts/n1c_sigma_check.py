# N1c check: large-tt log coefficient of an LF triangle (gluon l, quarks k1-l, k2-l), d-dim l_T = v + l_eps,
# |v|^2=(1-s)tt, l_eps^2 = s tt, phi-averaged. Generic numerator monomials (Feynman part deg<=2 over D1 D2 D3,
# xi-part deg<=4 over D1^2 D2 D3). Residue at the gluon pole (0<l+<k+), expansion in 1/tt.
import sympy as sp, itertools
lp, lm, tt, s, phi, x = sp.symbols('lp lm tt s phi x', positive=True)
kp, k1m, k2m, a1, a2, b1, b2 = sp.symbols('kp k1m k2m a1 a2 b1 b2', real=True)
v = sp.Matrix([sp.sqrt((1 - s) * tt) * sp.cos(phi), sp.sqrt((1 - s) * tt) * sp.sin(phi)])
K1, K2 = sp.Matrix([a1, b1]), sp.Matrix([a2, b2])
kv1, kv2 = (K1.T * v)[0], (K2.T * v)[0]
D1 = 2 * lp * lm - tt
D2 = 2 * (kp - lp) * (k1m - lm) - (K1.dot(K1) - 2 * kv1 + tt)
D3 = 2 * (kp - lp) * (k2m - lm) - (K2.dot(K2) - 2 * kv2 + tt)
lt2 = tt; ve2 = (1 - s) * tt; le2 = s * tt
def coeff(num, pw):
    f = num / (D1 ** pw * D2 * D3)
    pole = tt / (2 * lp)
    if pw == 1:
        r = sp.simplify((f * D1).subs(lm, pole) / (2 * lp))
    else:
        g = f * D1 ** 2 / (2 * lp) ** 2
        r = sp.diff(g, lm).subs(lm, pole)
    r = r.subs(tt, 1 / x ** 2)
    ser = sp.series(r, x, 0, 5).removeO()
    av = sp.integrate(sp.expand(ser), (phi, 0, 2 * sp.pi)) / (2 * sp.pi)
    av = sp.expand(sp.simplify(av))
    lead = av.coeff(x, 0); log = av.coeff(x, 2)   # tt^0 and tt^-1
    return sp.factor(lead), sp.Poly(sp.together(log).as_numer_denom()[0], s), sp.together(log).as_numer_denom()[1]
mons = {'lm': lm, 'lm^2': lm**2, 'lt2': lt2, 'le2': le2, 've2': ve2, 'kv1': kv1, 'kv1*kv2': kv1*kv2,
        'lm*kv1': lm*kv1, 'lm*le2': lm*le2, 'lm^2*le2': lm**2*le2, 'le2^2': le2**2, 'le2*ve2': le2*ve2,
        'lm^2*kv1^2': lm**2*kv1**2, 'kv1^2*le2': kv1**2*le2, 'lm*kv1*le2': lm*kv1*le2}
for name, m in mons.items():
    for pw in (1, 2):
        try:
            lead, P, den = coeff(m, pw)
            print(f"{name:12s} D1^{pw}: lead={lead}  log: deg_s={P.degree()}  den_has_s={den.has(s)}")
        except Exception as e:
            print(name, pw, 'ERR', e)
