#!/usr/bin/env python3
"""#337. One-loop quark coefficients of the Lean code against the literature.

Run python3 -I scripts/coefficient_literature.py with SciPy (a few seconds).
LEAN: CF, P0qq, nloQuarkF2 [P4.h14.c2], quarkLimit [P4.h14.d15], hardLimit [P4.h14.e8] and
conv [R.8], copied by hand from the definitions. conv is the literal formula of the definition.
LITERATURE, expansion parameter alpha_s/(4 pi):
  C   Collins, Foundations of Perturbative QCD, (9.54), F2-hat, includes a factor z.
  VVM Vermaseren, Vogt, Moch, hep-ph/0504242, (4.3), c_{2,ns}^(1)(x).
  MV  Moch, Vermaseren, hep-ph/9912355, (132), (135) moments and (157) c_{L,q}^(1)(x), F_L = F_2 - 2 x F_1.
Scale dependence: + P0 ln(Q^2/mu_f^2), P0 = 2 CF [(1+z^2)/(1-z)]_+ (DGLAP).
"""
from math import log, pi
from scipy.integrate import quad

CF = 4/3
Z2 = pi**2/6


def integral(f, a, b):
    return quad(f, a, b, epsabs=1e-12, epsrel=1e-11, limit=400)[0]


def conv(C, f, x):
    """[R.8], C = (delta, plus, reg)."""
    d, p, r = C
    return (d*f(x) + integral(lambda z: p(z)*(f(x/z)/z - f(x)), x, 1)
            - f(x)*integral(p, 0, x) + integral(lambda z: r(z)*f(x/z)/z, x, 1))


def zero(z):
    return 0.


# --- Lean ---
def nlo(lf):
    return (-9 - 2*pi**2/3,
            lambda z: (4*log(1-z) - 3 + lf*(2*(1+z**2)))/(1-z),
            lambda z: -2*(1+z)*log(1-z) - 2*(1+z**2)*(log(z)/(1-z)) + 6 + 4*z)


def quark_limit(lf):
    _, p, r = nlo(lf)
    return (0., lambda z: CF*(p(z) + r(z)), zero)


def hard_limit(i, lf):
    if i == 2:
        return quark_limit(lf)
    p = quark_limit(lf)[1]
    return (0., lambda z: p(z)/2, lambda z: -(2*CF*z))


# --- literature: delta, coefficients of the plus distributions, regular function ---
def collins(lf):
    # (9.54)/z at mu_f = mu; the product with the factor z leaves (delta, D_k) unchanged.
    return (-CF*(2*pi**2/3 + 9),
            lambda z: CF*(4*log(1-z)/(1-z) - 3/(1-z)) + lf*2*CF*(1+z*z)/(1-z),
            lambda z: CF*(-2*(1+z)*log(1-z) - 2*(1+z*z)/(1-z)*log(z) + 6 + 4*z))


def vvm(lf):
    def reg(x):
        x1, L0, L1 = 1-x, log(x), log(1-x)
        return CF*(-2*(1+x)*(L1-L0) - 4/x1*L0 + 6 + 4*x)
    return (-CF*(9 + 4*Z2),
            lambda x: CF*(4*log(1-x) - 3)/(1-x) + lf*2*CF*(1+x*x)/(1-x), reg)


def c_long(z):
    return 4*CF*z


def against(source, i, lf, f, x):
    """F_i / weight from the source: C1 = (C2 - C_L)/2, F1 = (F2 - F_L)/(2x)."""
    c2 = conv(source(lf), f, x)
    if i == 2:
        return c2
    return (c2 - integral(lambda z: c_long(z)*f(x/z)/z, x, 1))/2


def moment(C, n):
    """int_0^1 z^(n-1) C(z) dz, plus parts subtracted at z = 1."""
    d, p, r = C
    return d + integral(lambda z: (z**(n-1) - 1)*p(z), 0, 1) + integral(lambda z: z**(n-1)*r(z), 0, 1)


def S1(n):
    return sum(1/k for k in range(1, n+1))


def mellin_c2(n):
    """Moch, Vermaseren (132), c_{2,q}^(1)(N)."""
    def S2(m):
        return sum(1/k**2 for k in range(1, m+1))
    def S11(m):
        return sum(S1(k)/k for k in range(1, m+1))
    return CF*(-9 - 3*S1(n-1) + 4*S1(n+1) + 2*S1(n) + 2*S11(n-1) + 2*S11(n+1) - 2*S2(n-1) - 2*S2(n+1))


def mellin_cl(n):
    """Moch, Vermaseren (135), c_{L,q}^(1)(N)."""
    return 4*CF*(S1(n+1) - S1(n))


def rel(a, b):
    return abs(a-b)/max(abs(a), abs(b), 1e-30)


TESTS = [('z^.5 (1-z)^3', lambda y: y**.5*(1-y)**3), ('z^-.3 (1-z)^4', lambda y: y**-.3*(1-y)**4)]
POINTS = [(i, name, f, x, lf) for i in (1, 2) for name, f in TESTS
          for x in (.01, .1, .4, .8) for lf in (-1.7, 0., 2.3)]


def worst(lean=hard_limit, long=None):
    global c_long
    old = c_long
    if long:
        c_long = long
    err = [max(rel(conv(lean(i, lf), f, x), against(s, i, lf, f, x)) for i, _, f, x, lf in POINTS)
           for s in (collins, vvm)]
    c_long = old
    return err


if __name__ == '__main__':
    ec, ev = worst()
    print(f'{len(POINTS)} convolutions, F1 and F2, 4 x, 3 scales: largest relative difference '
          f'Collins {ec:.1e}, VVM {ev:.1e}')
    assert max(ec, ev) < 1e-7
    pieces = max(rel(collins(0)[j](z), vvm(0)[j](z)) for j in (1, 2) for z in (.03, .2, .5, .77, .96))
    assert rel(collins(0)[0], vvm(0)[0]) < 1e-14 and pieces < 1e-12
    print('Collins and VVM agree part by part (delta, plus, regular).')
    print('  N   Lean C2 moment     MV (132)           Lean C1 moment   (C2 - CL)/2')
    for n in (1, 2, 3, 6, 10):
        m2, m1 = moment(hard_limit(2, 0), n), moment(hard_limit(1, 0), n)
        h = mellin_c2(n)
        print(f'{n:3d} {m2:16.10f} {h:16.10f} {m1:19.10f} {(h-mellin_cl(n))/2:16.10f}')
        assert abs(m2-h) < 1e-8 and abs(m1-(h-mellin_cl(n))/2) < 1e-8
    # Sum rules: Adler (C2, N = 1) has no correction; 2 C1 at N = 1 gives -2 CF (a_s), i.e. 1 - 2 alpha_s/(3 pi).
    a, b = moment(hard_limit(2, 0), 1), 2*moment(hard_limit(1, 0), 1)
    print(f'Sum rules at N = 1: C2 {a:.1e} (0), 2 C1 {b:.10f} ({-2*CF:.10f})')
    assert abs(a) < 1e-9 and abs(b+2*CF) < 1e-9
    # Controls that must fail.
    def bad_delta(i, lf):
        d, p, r = hard_limit(i, lf)
        return (d + .05, p, r)
    controls = {'delta shifted by 0.05': worst(bad_delta)[0],
                'opposite sign of ln(Q^2/mu_f^2)': worst(lambda i, lf: hard_limit(i, -lf))[0],
                'C_L halved': worst(long=lambda z: 2*CF*z)[0]}
    for k, v in controls.items():
        print(f'control, {k}: {v:.1e}')
        assert v > 1e-3
