#!/usr/bin/env python3
"""OL1 (#336), numerical regression for P4.h15. Run with Python 3, NumPy and SciPy.

The hard region uses the DIS trace and cut Jacobians, independently of the
Beta polynomial on the coefficient side. Soft classes use a finite quadrature
target (weighted samples of open spin chains), common colour and outer measures
absorbed into sample weights. This tests matching and multiplicities, not the
continuum target integrations or a reconstruction of Lean graph enumeration.
See coverage printed by main. Units strip a common C_F from the hard kernels.
"""
import sys
from fractions import Fraction
from math import gamma, pi
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import beta, roots_jacobi

sys.path.insert(0, str(Path(__file__).resolve().parent))
import study_a_chain as A
import study_b_region_kernel as R
import b94_two_emissions as W

X, Q = R.x, R.Q
MUR, MUF = 1.3, .83
CF = 4 / 3
EPS = (-.30, -.40, -.45)
TOL = 1e-8


def density(y, anti):
    return y ** (.75 if anti else .5) * (1 - y) ** (4 if anti else 3)


def jacobi(n, a, b):
    """Nodes and weights on (0,1) for (1-u)^a u^b."""
    # SciPy evaluates an unused singular recurrence branch when a+b=-1.
    with np.errstate(divide="ignore", invalid="ignore"):
        t, w = roots_jacobi(n, a, b)
    assert np.isfinite(t+w).all()
    return (t + 1) / 2, w / 2 ** (a + b + 1)


def real_dis(e, i, anti, n=32):
    # In R.region_real use z = x P+/k+, u = l-/q-. The change of
    # variables and the two cut Jacobians together give 2 pi² x P+ / z².
    v, wz = jacobi(n, -1-e, 0)
    z = (X + (1-X)*v)[:, None]
    u, wu = jacobi(n, -e, -1-e)
    kp = X * R.Pp / z
    lp = (kp + R.qp) * (1-u)
    lt = np.sqrt(2 * lp * R.qm * u)
    factor = ((2*pi)**(-4+2*e) * MUR**(2*e) * 4*pi * 2*pi**2 * X*R.Pp
              * pi**(1-e)/gamma(1-e))
    weight = ((1-X)**(-e) * wz[:, None] * wu * (Q*Q/z)**(-e)
              * (1-z) * u * density(X/z, anti) / z**2)
    return [factor * np.sum(weight * R.H_real(p, kp, lp, lt, 4-2*e, i))
            for p in 'abc']


def coefficient(e, i, anti):
    # G.37.R12, P4.h14.e and the R.8 subtraction. Unlike the DIS
    # integral this route integrates the angular polynomial analytically.
    a, b, c = beta(1-e, -e), beta(1-e, 1-e), beta(2-e, 1-e)
    pref = (4*pi)**e / gamma(1-e) * (MUR/Q)**(2*e)
    def real(z):
        poly = (4*((e-1)**2*(1+z*z)-2*e*(e-1)*z)*a
                + 4*(2*z-1)*(e*e-1)*b - 4*(e-1)**2*c
                - 8*(3-2*e)*(e-1)*z*(1-z)*c)
        return pref/(2-2*e) * z**e * (1-z)**(-1-e) * poly

    B = .5 if i == 1 else 1.
    fx = density(X, anti)
    def test(z):
        return density(X/z, anti)/z
    def integ(fn, lo=X, hi=1):
        return quad(fn, lo, hi, epsabs=1e-11, epsrel=1e-10, limit=180)[0]
    def plus(fn):
        return integ(lambda z: fn(z)*(test(z)-fx)) - fx*integ(fn, 0, X)
    # Integrate the real endpoint on (0,1) via a second Jacobi rule.
    z, w = jacobi(12, -1-e, e)
    delta = w @ (real(z) * z**(-e) * (1-z)**(1+e))
    # Partonic virtual graph sum from the independent residue polynomial.
    virtual = R.vertex(Fraction(str(e)), 2, MUR/Q)
    S = (4*pi)**e / gamma(1-e)
    d2 = -S/e
    Z = (MUF/MUR)**(-2*e) * (-S/e)
    P = lambda z: 2*(1+z*z)/(1-z)
    longitudinal = 0 if i == 2 else integ(
        lambda z: pref * 4*(1-e)*c*z*(z/(1-z))**e*test(z))
    # 2 current insertions, struck insertion and external residue -δ₂.
    part_delta = delta + virtual + 2*d2 - d2 - d2
    hard = B*(part_delta*fx + plus(lambda z: real(z) - Z*P(z))) - longitudinal
    return hard, Z*plus(P), d2, B*(delta*fx + plus(real))-longitudinal, B*virtual*fx


def vertex_dis(e, i):
    """Single vertex after the l^- residue in R.virtual, taking eta down to
    zero for e < 0. The first partial fraction vanishes as eta^(-e).
    Factor u^(-1-e) (1-u)^(-e) out before numerical integration.
    """
    u, w = jacobi(24, -e, -1-e)
    kp, d = X*R.Pp, 4-2*e
    delta = u*(1-u)*Q**2
    momenta = dict(n=(1., 0, 0), k=(kp, 0, 0), q=(R.qp, R.qm, 0),
                   P=(R.Pp, 0, 0), l=(u*kp, delta/(2*(1-u)*kp), 1j*np.sqrt(delta)))
    dot = R.dotter(momenta)
    K, L, M, N = R.V(k=1, q=1), R.V(k=1, q=1, l=-1), R.V(k=1, l=-1), R.V(n=1)
    num = R.proj(lambda r, s: [K, R.A, L, r, M, R.A, N, s], d, dot, i)
    born = R.proj(lambda r, s: [K, r, N, s], d, dot, i)
    pref = (4*pi)**2 * MUR**(2*e) * (2*pi)**(-d) * 2*pi
    return pref/2 * pi**(1-e)*gamma(e)*(Q**2)**(-1-e)*(w @ num)/born


def chains(D, anti):
    """Return separate DIS and PDF samples for all eight classes.
    Mirror classes use conjugation. The target carries an absorptive phase
    for the virtual pair so that their real sum is nonzero.
    """
    alg = A.Alg(D)
    spin = A.Alg(4).gm/2 + .13*A.g4[1]
    if anti:
        C = 1j*A.g4[2] @ A.g4[0]
        spin = C @ spin.T @ C
    rows = {}
    def add(name, dis, pdf, weight, mirror=None):
        def project(m):
            return weight*np.trace(m @ spin)
        rows[name] = np.array([project(A.CUTQF*dis[f]) for f in ('F1','F2')]
                              + [project(pdf)])
        if mirror:
            rows[mirror] = rows[name].conjugate()

    lp = .28 if anti else .21
    p = A.vec(X*R.Pp+lp, -.35, .2, -.13, 0)
    l = A.onshell(lp, .25, .32, 0)
    r = (alg, l, p, 0.)
    add('ladder', A.lad_top(*r), A.lad_pdf(*r), .00023)
    add('mixed LR', A.int_x(*r), A.real_pdf(*r)*A.eik(False, lp, 0), .00017, 'mixed RL')
    p[0] -= lp
    l = A.vec(.19, -.2, .27, .13, 0)
    v = (alg, l, p, 0.)
    add('mixed LL', A.ver_x(*v), A.ver_pdf(*v)*A.eik(True, -l[0], 0),
        (.6+.4j)*.00007, 'mixed RR')
    for order, weight in [('LL', .00011), ('LR', .00008)]:
        args = (alg, order, A.vec(lp, .12, .1, .3, 0), A.vec(.31, -.2, .4, .1, 0), 0.)
        add('wilson '+order, A.two(*args), A.two_pdf(*args), weight,
            'wilson RR' if order == 'LL' else None)
    return rows


def setup():
    A.KIN = (A.vec(R.Pp, 0, 0, 0, 0), A.vec(R.qp, R.qm, 0, 0, 0), Q, X)
    A.qm = R.qm
    A.CUTQ = A.vec(0, R.qm, 0, 0, 0)
    A.CUTQF = pi/R.qm


def rel(a, b):
    return abs(a-b)/max(abs(a), abs(b), 1e-30)


def check(name, a, b):
    err = rel(a, b)
    if not err < TOL:
        raise AssertionError(f'{name} DIS={a} RHS={b} relative={err}')
    return err


def target_sectors():
    import p4_k2_classify as P
    counts = set()
    for g in P.enumerate_graphs(2, True).values():
        target = [f for edge in g.edges for v, f in edge if v == 0]
        if sum(map(P.isq, target)) == 2:
            counts.add(target.count('g'))
    assert 1 not in counts and 2 in counts, counts
    for left in (True, False):
        lam, residual = W.hard_one(left, .7)
        assert residual < TOL
        check('one external K', lam, W.vert(left)*W.seg(left, -.7 if left else .7, 0))
    print('One external g vanishes by power parity at k=2. Checked both k=1 K insertions.')


def reversed_samples():
    """Check the reversal used in the sum on independent labelled graphs."""
    import random
    import antiquark_real_region as real
    B, P, lab = real.B, real.P, real.A
    rng = random.Random(336)
    nr = np.random.default_rng(336)
    needed = {'ladder', *real.NAMES}
    for graph in P.enumerate_graphs(2, True).values():
        if P.leg_correction(graph):
            continue
        vp, *data = P.labelled(graph, rng)
        g = lab.Lab(*data, {vp[v] for region in P.regions(graph) for v in region})
        h = g.chain()
        if h is None or not g.left(g.pair[h[0]]) or lab.name(g) not in needed:
            continue
        name = lab.name(g)
        needed.remove(name)
        pt = lab.Term(g, rng, 'twobody', .43, dreg=True)
        pt.eta = .37
        pt.L = pt.L + nr.normal(size=pt.L.shape)
        amp = nr.normal(size=(4,4)) + 1j*nr.normal(size=(4,4))
        t, x, y = (g.vtx[h[j]] for j in (0, 1, 4))
        regions = {'T': {t}, 'X': {t, x}, 'Y': {t, y}, 'B': {t, x, y}}
        for key in (B.LISTS if name == 'ladder' else ['T']):
            q, a = B.Reg(g, pt), B.Reg(g.rev(), pt)
            for s in reversed(key):
                q.approx(regions[s])
                a.approx(regions[s])
            for e in EPS:
                u, su, _ = B.value(q, 4-2*e, real.C.T @ amp @ real.C.T)
                v, sv, _ = B.value(a, 4-2*e, amp, anti=True)
                for j in (0, 1):
                    if 'X' in key or 'Y' in key:
                        assert max(abs(u[j]), abs(v[j])) <= 1e-10*max(su, sv), key
                    else:
                        check(name+' reversed '+key, u[j], v[j])
    assert not needed, needed
    print('Checked labelled ladder nests and hard real reversal at all three epsilon values.')


def main():
    setup()
    target_sectors()
    if Path(__file__).with_name("antiquark_real_region.py").exists():
        reversed_samples()
    else:
        print("Skipped auxiliary reversed graphs (requires antiquark_real_region.py from main).")
    samples = {a: (chains(4, a), chains(6, a)) for a in (False, True)}
    worst = 0.
    controls = []
    print(' eps   F  target    g sectors        DIS regions           Born+hard       relative')
    for e in EPS:
        for i in (1, 2):
            vertex = vertex_dis(e, i)
            w, B = R.W[i], .5 if i == 1 else 1.
            total = np.zeros(2, complex)
            for anti, charge in [(False, 2/3), (True, -1/3)]:
                fx = density(X, anti)
                real = real_dis(e, i, anti)
                hard, z, d2, real_ref, virt_ref = coefficient(e, i, anti)
                vpair = B*fx*(vertex + vertex.conjugate())
                check('ladder + interference (both) + struck', sum(real), w*real_ref)
                check('vertex pair', vpair, virt_ref)
                # Ward identity, two currents and the struck counterterm.
                d1 = -(4*pi)**e/(gamma(1-e)*e)
                dis0 = CF*(sum(real) + w*(vpair + B*fx*(2*d1-d2)))
                # Physical momenta only. After the photon projection, at
                # most one free index sum remains, affine in D.
                four, six = samples[anti]
                rows = {k: m-e*(six[k]-m) for k, m in four.items()}
                for k, row in rows.items():
                    check(k, row[i-1], w*B*row[2])
                for two in (False, True):
                    dis = sum(row[i-1] for k, row in rows.items()
                              if two or not k.startswith('wilson'))
                    pdf = rows['ladder'][2] + sum(rows['mixed '+s][2]
                                                 for s in ('LL','LR','RL','RR'))
                    if two:
                        pdf += sum(rows['wilson '+s][2] for s in ('LL','LR','RR'))
                    ren = pdf + CF*(d2*fx + z)
                    lhs = charge**2*(dis0 + dis)
                    rhs = charge**2*w*(B*ren + CF*hard)
                    err = check('sum', lhs, rhs)
                    worst = max(worst, err)
                    print(f'{e:5.2f}  {i}  {"qbar" if anti else "q":6}    0,1{",2" if two else "  "}'
                          f'   {lhs.real:19.12g} {rhs.real:19.12g}    {err:.2e}')
                    if two:
                        total += [lhs, rhs]
                        controls.append((rel(lhs, rhs+charge**2*w*B*CF*d2*fx),
                                         rel(lhs-charge**2*rows['wilson LR'][i-1], rhs)))
            err = check('charge sum', *total)
            worst = max(worst, err)
            print(f'{e:5.2f}  {i}  sum       0,1,2   {total[0].real:19.12g} {total[1].real:19.12g}    {err:.2e}')
    residue, wilson = np.min(controls, axis=0)
    print(f'Largest relative difference {worst:.3g}. Minimum errors omitting -δ₂ {residue:.3g}, LR {wilson:.3g}')
    assert min(residue, wilson) > 100*TOL
    print("""Covered hard ladder, both interference orders, struck, both vertices,
current and struck CT, eight PDF partners, PDF δ₂, Z and partonic residue.
Assumed ledger label counts, mirrors, flow reversal, ladder X/Y zeros,
region PDF CT zeros, no-region/tadpole/scaleless and gluon ladder/box zeros,
target-leg CT exclusion and zero gluon Born/tree PDF. Finite soft samples only.""")


if __name__ == '__main__':
    main()
