#!/usr/bin/env python3
"""B65 k=2 check. Run python3 -B scripts/b65_check.py (SymPy).

Use the B62 Dirac basis, suppress its diagnostic output, and use the
phase-T matrix oracles for the base Ward pair. Strip the common 2 pi i
from upper residues, diagram phases/couplings, and the virtual hard-map
Jacobian and target scalar. Ray = (c,s), c²+s²=1.
"""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO

import sympy as sp

from phaseT_selfenergy import integrated as selfenergy_integrated
from phaseT_vertex import covariance_test, slash_vec

with redirect_stdout(StringIO()):
    from b62_region_poles import g0, g1, g2, g3, gm, gp, sl, dot, sub, eta, u, c, s

R = sp.Rational
I = sp.I
q = (-1, R(5, 4), 0, 0)
kplus, kt = R(3, 2), R(1, 3)
Kplus = kplus + q[0]
kminus = kt**2 / (2*Kplus) - q[1]
mapped = (1, kminus, kt, 0)
hat = (1, 0, 0, 0)
Khat = (0, q[1], 0, 0)
P = (2, R(1, 2), 0, 0)
target = gm/2  # tr(gp/2 * target) = 1
target_row = (gp/2 * target).diagonal()

# [GE.E7] F1 photon projector (sum diagonal and P P parts separately).
pt2 = dot(P, P) + dot(P, q)**2 / (-dot(q, q))
photons = [(R(sign, 2), gamma, gamma)
           for sign, gamma in zip((-1, 1, 1, 1), (g0, g1, g2, g3))]
photons.append((1/(2*pt2), sl(P), sl(P)))
born = sum(weight * sp.trace(right * sl(Khat) * left * gm/2)
           for weight, left, right in photons)


def contract(hard, middle, row):
    """GE.E10c product with the *same* right leg in each pair projection."""
    hard_column = (hard * gm/2).diagonal()
    return sum(row[b] * hard_column[r] *
               sp.prod(matrix[b, r] for matrix in middle)
               for b in range(4) for r in range(4))


def den(p):
    return dot(p, p) + I*eta


def upper_residue(graph, projections, plus):
    """Upper quark residue for 0 < l+ < khat+ (gluon and Khat-l below).

    T0 = {t}; T1 = {t,a} / {t,c}; T2 = {t,c,d}. A second T0
    projects k also in the previously exact lines of the left subgraph.
    """
    outer = hat if 0 in projections else mapped
    slope = -2*(outer[0]-plus)
    transverse = (c/u, s/u)
    pole = outer[1] - (outer[2]**2 -
                       2*outer[2]*c/u + u**-2 - I*eta)/(2*(outer[0]-plus))
    loop = (plus, pole, *transverse)
    X = sub(outer, loop)
    propagator = sl(X)/slope
    kline = sl(outer)/den(outer)
    y = sub(Khat, loop if 1 not in projections else (plus, 0, 0, 0))
    row = target_row
    if graph == 'V':
        def chain(left, right):
            if 1 not in projections:
                return right * sl(Khat) * (-2*propagator*left*sl(y)) / den(y), []
            hard = right * sl(Khat) * sl(loop) * sl(y) * left / (plus*den(y))
            middle = [gp/2 * propagator * gp * gm/2] if 0 in projections else []
            return hard, middle

        # With one pair at a, the left collinear piece ends at the target.
        factor = sp.trace(gp/2 * propagator * gp * target) if projections == (1,) else 1
    else:
        def chain(left, right):
            photon_chain = right * sl(Khat) * left
            if 1 not in projections:
                sigma_line = kline * (-2 * propagator)
                if 2 not in projections:
                    return photon_chain * sigma_line, []
                middle = [gp/2 * sigma_line * gm/2] if 0 in projections else []
                return photon_chain, middle
            sigma_line = sl(hat)/den(hat) * sl(loop)/plus
            split_c = gp/2 * propagator * gp
            if 2 in projections:
                middle = [gp/2 * sigma_line * gm/2]
                if 0 in projections:
                    middle.append(split_c * gm/2)
                return photon_chain, middle
            middle = [split_c * gm/2] if 0 in projections else []
            return photon_chain * sigma_line, middle

        if projections == (1, 2):
            row = (gp/2 * propagator * gp * target).diagonal()
            factor = 1
        elif 1 in projections and 0 not in projections:
            factor = sp.trace(gp/2 * propagator * gp * target)
        elif projections == (2,):
            factor = sp.trace(gp/2 * kline * (-2*propagator) * target)
        else:
            factor = 1
    result = sum(weight * contract(*chain(left, right), row)
                 for weight, left, right in photons)
    return sp.cancel(factor * result / den(loop)).subs(s**2, 1-c**2)


def ray_series(value):
    value = sp.cancel(value.subs(s**2, 1-c**2))
    series = sp.series(value, u, 0, 3).removeO().expand()
    return tuple(sp.factor(series.coeff(u, j)) for j in range(3))


def coeffs(residue):
    # Keep the singular part at finite eta distinct from a finite 4-d value.
    singular = sp.cancel(I*eta*residue).subs(eta, 0)
    if singular != 0:
        return ('1/(i eta)', ray_series(singular))
    return ('finite', ray_series(sp.cancel(residue).subs(eta, 0)))


def ward_oracles():
    kin = dict(kp=Fraction(kplus), km=Fraction(kminus), kap=Fraction(kt), Kp=Fraction(Kplus))
    vertex = covariance_test(kin, Fraction(4))
    sigma = selfenergy_integrated(dict(pp=kin['kp'], pm=kin['km'], kap=kin['kap']), Fraction(4))
    pslash = slash_vec(kin['kp'], kin['km'], kin['kap'], 0)
    assert all(abs(value-0.5) < 1e-12 and error < 1e-12 for value, error in vertex.values())
    assert all(abs(sigma.get(word, 0) + value/2) < 1e-12 for word, value in pslash.items())
    print('Phase T base UV coefficients:', vertex['e'][0], sigma[(1,)]/float(pslash[(1,)]))


def remainder_tails(rows, kind):
    return tuple(sp.factor(sum((-1)**len(indices) * values[j]
                               for indices, (tag, values) in rows.items() if tag == kind))
                 for j in range(3))


if __name__ == '__main__':
    ward_oracles()
    plus = sp.Symbol('p', positive=True)
    witness = R(3, 4)
    print('kminus =', kminus, ', lplus =', witness, ', F1 projected Born =', born)
    vertex = {}
    endpoint = 0
    for indices in [(0,), (1,), (0, 1)]:
        residue = upper_residue('V', indices, plus)
        tag, values = coeffs(residue)
        vertex[indices] = tag, tuple(value.subs(plus, witness) for value in values)
        rapidity = sp.factor(sp.limit(plus * sp.cancel(residue.subs(eta, 0)), plus, 0))
        endpoint += (-1)**len(indices) * rapidity
        print('V', indices, tag, values, 'lim(p F) =', rapidity)
    v_tail = remainder_tails(vertex, 'finite')
    assert v_tail == (0, 0, R(45, 32))
    assert sp.expand(endpoint) == 75*u**2/32
    print('V remainder with (b):', v_tail, '; lim(p r) =', endpoint)

    selfenergy = {}
    for indices in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]:
        selfenergy[indices] = coeffs(upper_residue('S', indices, witness))
        print('S', indices, *selfenergy[indices])
    pole_tail = remainder_tails(selfenergy, '1/(i eta)')
    assert pole_tail[0] == R(595, 48)
    print('S remainder with (b), coefficient of 1/(i eta):', pole_tail)
    print('S remainder with (b), finite contribution from -T2:', remainder_tails(selfenergy, 'finite'))
