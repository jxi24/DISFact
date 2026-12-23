#!/usr/bin/env python3
"""B104 (A): k = 2 DIS region terms with one inner gluon in the variables (k^-, k_T) outside, (l^+, l_T) inside.  numpy.
Run: python3 -B scripts/b104_region_terms.py        (NOTES/design-dimreg-limit.md, section 5)
Kernels (Dirac traces) from b99_options_check.py, at eta = 0.  4-dimensional numerators; the eps-dependence is that of the measure.
"0" = T_{T}, "C" = T_{T,x} (rung: T_{T,x,y}), "0C" = nested, "G" = exact.
"""
import math
import random
import numpy as np
from b99_options_check import GM, GP, Kin, N_rung, N_vertex, XB, phi, plus_real, plus_virt, real, sl, sq, sub

random.seed(7)


def R(o, t, K, lp, lT):
    """real cut at fixed (k^-, k_T), density in dl^+ d^2l_T, blob divided out"""
    lt2 = lT[0] ** 2 + lT[1] ** 2
    lm = lt2 / (2 * lp)
    v = real(o, t, K, lm, lT) * lm / lp
    if t == 'G':
        return v
    kp = XB + lp + (lt2 / (2 * (K.q[1] - lm)) if t == '0' else 0)
    return v / phi(kp, K.km, K.kT)


def V(o, t, K, lp, lT):
    """virtual cut at khat^+ = xP^+, blob and outer weight divided out"""
    kp = XB + K.kT2 / (2 * K.Km)                      # coordinate l_k^+ that gives K.km
    w = phi(XB, K.km, K.kT) * K.kT2 / (2 * (kp - XB) ** 2) / K.q[1]
    return plus_virt(o, t, K, kp, lp, lT) / w


def spread(xs):
    return (max(xs) - min(xs)) / max(abs(x) for x in xs)


def rnd_kin():
    return Kin(10.0, -random.uniform(.2, 1.5), (random.uniform(-.7, .7), random.uniform(.1, .7)))


def pdf(kind, K, kp, lp, lT):
    """PDF integrand at l^2 = 0 (independent of the DIS code): Wilson graph or rung, blob gamma^-"""
    k = (kp, K.km, *K.kT)
    l = (lp, (lT[0] ** 2 + lT[1] ** 2) / (2 * lp), *lT)
    r = sub(k, l)
    if kind == 'wilson':
        return (np.trace(GM @ GP @ sl(r) @ GP) / sq(r) / lp / (2 * lp)).real
    G = [(GP, GM, 1), (GM, GP, 1)] + [(x, x, -1) for x in GTs]
    return (sum(e * np.trace(GM @ x @ sl(r) @ GP @ sl(r) @ y) for x, y, e in G) / sq(r) ** 2 / (2 * lp)).real


from b99_options_check import GT as GTs


def pairing():
    print('1. content = Born x PDF: ratio of the T_{T,x} (rung: T_{T,x,y}) integrand to the PDF integrand at random (k^-, k_T, l^+, l_T)')
    for name, f in (('virtual, Wilson', lambda K, lp, lT: V('vertex', 'C', K, lp * XB, lT) / pdf('wilson', K, XB, lp * XB, lT)),
                    ('real, Wilson', lambda K, lp, lT: R('vertex', 'C', K, lp, lT) / pdf('wilson', K, XB + lp, lp, lT)),
                    ('rung', lambda K, lp, lT: R('rung', 'C', K, lp, lT) / pdf('rung', K, XB + lp, lp, lT))):
        xs = [float(f(rnd_kin(), random.uniform(.05, .95), (random.uniform(-3, 3), random.uniform(-3, 3)))) for _ in range(40)]
        print('   %-16s ratio %.6f, relative spread %.1e' % (name, xs[0], spread(xs)))
        assert spread(xs) < 1e-9


def scaleless():
    print('2. scaleless values: l_T^2 x integrand at fixed l^+ is constant in l_T, so the l_T integral gives ~ (-i eta)^-eps -> 0 (Re eps < 0)')
    K = rnd_kin()
    for o, t, f in (('vertex', '0C', V), ('vertex', '0C', R), ('rung', '0C', R), ('struck', '0', V)):
        ws, worst = [], 0
        for lp in (.03, .1, .25):
            xs = [float(f(o, t, K, lp, (s * math.cos(a), s * math.sin(a)))) * s * s for s in (1e-2, .3, 5.) for a in (.3, 2.)]
            worst = max(worst, spread(xs) if max(map(abs, xs)) > 0 else 0)
            ws.append(xs[0] * lp)
        print('   %-6s %-3s %s: spread %.1e; l^+ x coefficient at l^+ = .03, .1, .25: %s' % (
            o, t, 'virtual' if f is V else 'real   ', worst, ' '.join('%.3g' % w for w in ws)))
        assert worst < 1e-6


def t0_real():
    print('3. T_{T}, real cut: w = khat^+ - xP^+ = l^+/(1-y), y = l^-/q^-; measure dw dy, factor (l_T^2)^-eps = (2 w y(1-y) q^-)^-eps.')
    print('   integrand x w at w -> 0 must be finite, and exponents a0, a1 of y -> 0, 1 must be >= -1: value = int dw w^(-1-eps) F(xP^+ + w) H(w, eps)')
    K = rnd_kin()
    qm = K.q[1]

    def h(o, w, y):
        lp, lt = w * (1 - y), math.sqrt(2 * w * (1 - y) * y * qm)
        a = sum(float(R(o, '0', K, lp, (lt * math.cos(p), lt * math.sin(p)))) for p in (.2, 1.8)) / 2
        return a * math.pi * 2 * w * qm * (1 - y) ** 2 * (w if o != 'rung' else 1)
    for o in ('struck', 'vertex', 'rung'):
        small = [h(o, w, .4) for w in (1e-3, 1e-5, 1e-7)]
        ends = []
        for g in (lambda z: h(o, 1e-3, z), lambda z: h(o, 1e-3, 1 - z)):
            a, b = abs(g(1e-4)), abs(g(1e-6))
            ends.append(math.log(a / b) / math.log(100) if a > 0 and b > 0 else float('inf'))
        print('   %-6s %s at w = 1e-3, 1e-5, 1e-7: %s; a0 = %.3f, a1 = %.3f' % (
            o, 'w x integrand' if o != 'rung' else 'integrand    ', ' '.join('%.5g' % s for s in small), *ends))
        assert abs(small[2]) <= abs(small[1]) * 1.001 and min(ends) > -1.01
        tot = lambda e, c: sum(  # H(0, eps) by the substitution y = logistic
            .05 * s * (1 - s) * (s * (1 - s)) ** (-e) * h(o, c, s) for s in (1 / (1 + math.exp(-.05 * i)) for i in range(-500, 501)) if 1 - s > 1e-10)
        print('          -eps H(w = 1e-6, eps) at eps = -.4, -.3, -.2: %s' % ' '.join('%.5g' % (-e * tot(e, 1e-6)) for e in (-.4, -.3, -.2)))


def t0_virtual():
    print('4. T_{T}, virtual vertex: integrand = a/l_T^2 + b/(l_T^2 + X(1-X)Q^2), X = l^+/xP^+; value Gamma(eps) int dX b (X(1-X)Q^2)^-eps')
    K = rnd_kin()

    def fit(X, chk=False):
        lp, D = X * XB, X * (1 - X) * K.Q2
        f = lambda t: float(V('vertex', '0', K, lp, (math.sqrt(t) * .6, math.sqrt(t) * .8)))
        t1, t2 = D * .3, D * 5
        A = np.array([[1 / t1, 1 / (t1 + D)], [1 / t2, 1 / (t2 + D)]])
        a, b = np.linalg.solve(A, [f(t1), f(t2)])
        if chk:
            return max(abs(f(t) / (a / t + b / (t + D)) - 1) for t in (D * .01, D, D * 100))
        return b
    print('   fit residual %.1e' % max(fit(X, True) for X in (.1, .5, .9)))
    assert max(fit(X, True) for X in (.1, .5, .9)) < 1e-6
    e0 = math.log(abs(fit(1e-3) / fit(1e-5))) / math.log(100)
    e1 = math.log(abs(fit(1 - 1e-3) / fit(1 - 1e-5))) / math.log(100)
    print('   exponents of b at X -> 0, 1: %.3f, %.3f (need >= -1)' % (e0, e1))
    assert min(e0, e1) > -1.01


def exact():
    print('5. exact real cuts (no hardPlus), fixed (l_k^+, k_T), final-state collinear point l_T = y K_T + r: r^2 x integrand as r -> 0, and soft y -> 0')
    K = Kin(10.0, -.4, (.3, .2))
    kp = XB + .2
    for o in ('struck', 'vertex', 'rung'):
        v = lambda y, r: float(plus_real(o, 'G', K, kp, y * .2, (y * K.kT[0] + r * .8, y * K.kT[1] + r * .6)))
        c = [v(.4, r) * r * r for r in (1e-2, 1e-3, 1e-4)]
        s = [v(y, math.sqrt(y * (1 - y)) * .3) * y * y for y in (1e-2, 1e-3, 1e-4)]
        print('   %-6s collinear %s; soft, times y^2 at fixed P^2: %s' % (o, ' '.join('%.4g' % x for x in c), ' '.join('%.4g' % x for x in s)))


if __name__ == '__main__':
    pairing()
    scaleless()
    t0_real()
    t0_virtual()
    exact()
