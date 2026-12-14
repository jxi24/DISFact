#!/usr/bin/env python3
"""B65 checks under a single pair projection and an off-shell target-leg limit.

Run python3 -B scripts/b65_check_nd.py from the worktree root (SymPy).
The normalization, upper-residue convention, and F1 witness are those of
b65_check.py and b65_check_ac.py. All displayed coefficients have physical signs.
For a nested term, keep the pair cut of the larger region and apply the
smaller region's momentum substitutions and K-gluon rule.
"""
import sympy as sp

import b65_check as B

p = sp.Symbol("p", positive=True)
u, c, s = B.u, B.c, B.s
z = sp.Symbol("z", negative=True)  # spacelike projected-leg virtuality h^2
h = (1, z / 2, 0, 0)
hslash = B.sl(h)
target = B.target
gp = B.gp
born = B.born


def rational(expr):
    return sp.factor(sp.cancel(expr.subs(s**2, 1 - c**2)))


def hard_trace(line):
    return sum(weight * sp.trace(right * B.sl(B.Khat) * left * line)
               for weight, left, right in B.photons)


def collinear_trace(line):
    return born * sp.trace(gp / 2 * line)


def selfenergy(outer, k_projection, k_gluon, pair_at_d):
    """Upper quark residue on 0 < p < 1, with eta -> 0 at fixed z < 0."""
    slope = -2 * (1 - p)
    x_trans2 = outer[2]**2 - 2 * outer[2] * c / u + 1 / u**2
    loop = (p, outer[1] + x_trans2 / slope, c / u, s / u)
    quark = B.sl(B.sub(outer, loop)) / slope
    k_line = hslash / z if k_projection else B.sl(outer) / B.dot(outer, outer)
    if k_gluon:
        hard = k_line * B.sl(loop) / p
        if pair_at_d:
            numerator = collinear_trace(hard * quark * gp * target)
        else:
            numerator = hard_trace(hard * target) * sp.trace(gp / 2 * quark * gp * target)
    else:
        trace = collinear_trace if pair_at_d else hard_trace
        numerator = trace(k_line * (-2 * quark) * target)
    return rational(numerator / B.dot(loop, loop))


def terms(projected_in_loop):
    exact = B.mapped
    return {
        (): selfenergy(exact, False, False, False),
        (0,): selfenergy(projected_in_loop, True, False, False),
        (1,): selfenergy(exact, True, True, False),
        (2,): selfenergy(exact, False, False, True),
        (0, 1): selfenergy(projected_in_loop, True, True, False),
        (0, 2): selfenergy(projected_in_loop, True, False, True),
        (1, 2): selfenergy(exact, True, True, True),
        (0, 1, 2): selfenergy(projected_in_loop, True, True, True),
    }


def pole_part(value):
    return rational(z * value).subs(z, 0)


def signed_sum(values):
    return rational(sum((-1)**len(indices) * value for indices, value in values.items()))


def vertex(outer):
    original = B.mapped
    try:
        B.mapped = outer
        return rational(-B.upper_residue("V", (1,), p).subs(B.eta, 0))
    finally:
        B.mapped = original


def main():
    B.ward_oracles()
    witness = {p: sp.Rational(3, 4), u: 1}
    values = terms(h)
    poles = {indices: pole_part(value) for indices, value in values.items()}
    assert poles == {indices: pole_part(value) for indices, value in terms(B.hat).items()}
    assert values[()] == values[(2,)]
    assert values[(0,)] == values[(0, 2)]
    for indices in [(0,), (1,)]:
        old = B.upper_residue("S", indices, p)
        old_pole = rational(sp.I * B.eta * old).subs(B.eta, 0)
        assert rational(poles[indices] - old_pole) == 0
    old_t2 = rational(B.upper_residue("S", (2,), p).subs(B.eta, 0))
    assert rational(values[(2,)] - old_t2) == 0

    print("S terms at fixed p, u = 1/|l_T|, c = cos(theta), z = h^2 < 0")
    for indices, value in values.items():
        pole = poles[indices]
        finite = rational(value - pole / z).subs(z, 0)
        print(indices, "z*F at z=0:", pole, "finite part:", finite)
        print("   rays (lambda^0, lambda^-1, lambda^-2):",
              B.ray_series(pole), B.ray_series(finite))

    pole = signed_sum(poles)
    assert rational(pole - pole_part(signed_sum(values))) == 0
    lead, linear, log = B.ray_series(pole)
    assert lead == 0
    log_avg = sp.factor(log.subs(c**2, sp.Rational(1, 2)))
    assert sp.integrate(log_avg, (p, 0, 1)) == -sp.Rational(25, 8)
    assert sp.limit(p * pole, p, 0) == -5 * c * u / 6
    assert sp.limit((1 - p) * pole, p, 1) == 0
    print("S remainder z-pole ray:", (lead, linear, log))
    print("S remainder z-pole log average:", log_avg, "integral:", sp.integrate(log_avg, (p, 0, 1)))
    for indices in [(1,), (1, 2)]:
        term_log = B.ray_series(poles[indices])[2].subs(c**2, sp.Rational(1, 2))
        assert sp.limit(p * term_log, p, 0) == -sp.Rational(215, 36)
    at_positive_ray = pole.subs({**witness, c: 1})
    assert at_positive_ray == -sp.Rational(110, 97)

    # Both the log ray coefficient and the compensator are unchanged by c -> -c.
    # Their contributions drop out of this difference of UV-subtracted rays.
    pole_minus_linear = pole - u * linear
    ray_difference = (pole_minus_linear.subs({**witness, c: 1}) -
                      pole_minus_linear.subs({**witness, c: -1}))
    assert ray_difference == -sp.Rational(189130, 168489)
    print("S remainder z-pole at p=3/4, |l_T|=1, c=1:", at_positive_ray)
    print("After UV subtraction, z-pole difference between c=1 and c=-1:", ray_difference)

    v1, v01 = vertex(B.mapped), vertex(B.hat)
    v0 = rational(-B.upper_residue("V", (0,), p).subs(B.eta, 0))
    a_v0 = B.ray_series(v0)[2]
    a_s2 = B.ray_series(values[(2,)])[2].subs(c**2, sp.Rational(1, 2))
    assert sp.integrate(a_v0, (p, 0, 1)) == sp.Rational(5, 4)
    assert sp.integrate(a_v0 + a_s2, (p, 0, 1)) == 0
    difference = rational(v01 - v1)
    assert B.ray_series(difference) == (0, 0, 0)
    assert rational(B.ray_series(v1)[2] - 5 * (1 - p) / (2 * p)) == 0
    assert sp.limit(p * difference, p, 0) == 0
    assert difference.subs({**witness, c: 1}) == sp.Rational(5, 582)
    print("V difference under (n):", difference, "witness:", difference.subs({**witness, c: 1}))


if __name__ == "__main__":
    main()
