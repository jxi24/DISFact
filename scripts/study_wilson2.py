#!/usr/bin/env python3
"""P4.h12.b (#265): two target K gluons against the PDF graphs with two gluons on the Wilson line.  numpy.
Run: python3 scripts/study_wilson2.py        (NOTES/study-p4k2-matching.md section 5)

Part 1, graphs: `p4_k2_classify.py` enumerates the DIS and PDF cut graphs with g_s^2.  Listed: the class (two gluon legs of
the target on the quark line behind the photon vertex / on the Wilson line), and every graph where two target gluons meet in
a three-gluon vertex, with the clause that excludes it ([G.20c], [RG.5a]).
Part 3: two amplitudes allowed by H3 whose pole integral has no limit (NOTES/blockers/B161.md).
Part 4: the minus components at two small gluon plus momenta (B162).
Part 2, integrands: DIS / PDF at a point, for the sides LL, LR, RR, the quark and the antiquark flow, both labellings of the
two gluons, with the colour matrices of SU(3), relative to the Born pair.  Extends `study_a_chain.py` (quark flow, LL and
LR, without colour).  Definitions copied: tgtGluonKEntry [GE.E24m] (projected momentum, B133), qqg and propagators [GE.E22],
eikVertexD, eikLinesD [GE.E32b, d], eikonalVertexColor [GE.E9e] (sign -1 per emission for an antiquark operator).
It is a hand copy, not a run of Lean.
"""
import itertools, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import study_a_chain as S
import p4_k2_classify as C


def part1():
    print('1. graphs with g_s^2, up to labels and flavour')
    ok = True
    for name, dis in (('DIS', True), ('PDF', False)):
        gs = list((C.enumerate_graphs(2, True) if dis else C.enumerate_graphs(2, False, 'q0')).values())
        tot = [0] * 4; nT = 0
        for g in gs:
            other = lambda e: e[1][0] if e[0][0] == 0 else e[0][0]
            tg = [other(e) for e in g.edges if 0 in (e[0][0], e[1][0]) and e[0][1] == 'g']
            ex = C.leg_correction(g) is not None
            two = len(tg) == 2 and tg[0] == tg[1] and g.kinds[tg[0]] == C.GGG
            gg = any(k == C.GGG for k in g.kinds) and len(tg) >= 1 and any(g.kinds[v] == C.GGG for v in tg)
            tot[0] += gg; tot[1] += gg and not ex; tot[2] += two; tot[3] += two and not ex
            if two and dis: nT += any(set(A) == {0} for A in C.regions(g))
            if len(tg) == 2 and not ex:
                want = C.QQG if dis else C.EIK
                if all(g.kinds[v] == want for v in tg) and tg[0] != tg[1]:
                    quarklegs = sum(1 for e in g.edges if 0 in (e[0][0], e[1][0]) and C.isq(e[0][1]))
                    s = ''.join(sorted('L' if g.sides[v] else 'R' for v in tg))
                    print('   %s kept, two target gluons on two %s, sides %s, quark legs at T %d, regions %s' % (
                        name, want, s, quarklegs, [sorted(A) for A in C.regions(g)] if dis else '-'))
        print('   %s: enumerated %d; a target gluon on a ggg: %d, kept by [G.20c]/[G.21]: %d; two target gluons on one ggg: %d, kept: %d'
              % (name, len(gs), *tot))
        if dis: print('   DIS: of these, graphs for which {T} is a region even without [G.20c]: %d' % nT)
        ok &= tot[3] == 0
    return ok


# ---------------------------------------------------------------- part 2
def gellmann():
    L = np.zeros((8, 3, 3), complex)
    L[0][0, 1] = L[0][1, 0] = 1; L[1][0, 1] = -1j; L[1][1, 0] = 1j; L[2][0, 0] = 1; L[2][1, 1] = -1
    L[3][0, 2] = L[3][2, 0] = 1; L[4][0, 2] = -1j; L[4][2, 0] = 1j; L[5][1, 2] = L[5][2, 1] = 1
    L[6][1, 2] = -1j; L[6][2, 1] = 1j; L[7] = np.diag([1, 1, -2]) / np.sqrt(3)
    return L / 2


TA = gellmann(); ln, vec, hat = S.ln, S.vec, S.hat


def dis_term(A, left, right, anti, eta):
    """left, right: gluons (name, momentum into the hard part) on each side, from the current to the cut.
    Returns the 4 x 4 matrices {F1, F2} and the order of the colour matrices along the quark flow."""
    sg = -1 if anti else 1                                                       # momentum along the quark flow
    def side(gl, is_left):                                                       # current ... cut
        out = [('ph', is_left)]
        for i, (n, g) in enumerate(gl):
            rest = sum((hat(h) for _, h in gl[i:]), vec(0, 0, 0, 0, 0))
            out += [ln(sg * (S.CUTQ - rest), is_left), ('g', n, is_left)]
        return out
    a, b = side(left, True), side(right, False)
    if anti: a, b = b, a                                                         # the quark flow starts on the right
    ch = [S.T0] + a + [ln(sg * S.CUTQ, cut=True)] + b[::-1] + [S.T0]
    ends = {n: A.sl(hat(g)) / g[0] for n, g in left + right}                     # [GE.E24m], projected (B133)
    d = S.dis(A, ch, (0, len(ch) - 1), S.KIN, eta, [(1, ends)], True)
    return d, [f[1] for f in ch if f[0] == 'g']


def pdf_term(A, left, right, anti, eta):
    """left, right: gluons from the operator to the cut.  Colour order: quark flow, [GE.E9e]."""
    v = A.red(A.gp / 2) * (-1) ** (anti * (len(left) + len(right)))
    for gl, s in ((left, True), (right, False)):
        for i in range(len(gl)):
            v = v * S.eikv(s) * S.eik(s, -sum(g[0] for _, g in gl[i:]), eta)
    a, b = [n for n, _ in left], [n for n, _ in right]
    return v, (b + a[::-1] if anti else a + b[::-1])


def colour(order, lab):
    M = np.eye(3)
    for n in order: M = TA[lab[n]] @ M
    return M


def part2():
    print('2. DIS(eta) / (Born ratio x PDF(eta/(2 q^-))) - 1, 40 points, eta .3 and 1e-3, colour included')
    A = S.Alg(4); r = S.rng.uniform; ok = True
    for anti in (False, True):
        b, _ = dis_term(A, [], [], anti, .1); p0, _ = pdf_term(A, [], [], anti, .1)
        born = {F: S.ratio(S.CUTQF * b[F], p0)[0] for F in b}
        print('   %s: Born ratio F1 %.4f F2 %.4f' % ('antiquark' if anti else 'quark', born['F1'].real, born['F2'].real))
        for name, nl in (('LL', 2), ('LR', 1), ('RR', 0)):
            for perm in ((0, 1), (1, 0)):
                w = bad = badc = 0
                for eta in (.3, 1e-3):
                    for _ in range(20):
                        g = [vec(r(-.4, .5), *r(-1, 1, 3), 0) for _ in range(2)]
                        gl = [('g%d' % i, g[i]) for i in perm]; L, R = gl[:nl], gl[nl:]
                        lab = {'g0': S.rng.integers(8), 'g1': S.rng.integers(8)}
                        d, co = dis_term(A, L, R, anti, eta); n, cp = pdf_term(A, L, R, anti, eta / (2 * S.qm))
                        n2, _ = pdf_term(A, L, R, anti, -eta / (2 * S.qm))
                        cd, cn = colour(co, lab), colour(cp, lab)
                        for F in d:
                            X = np.kron(S.CUTQF * d[F], cd); Y = np.kron(born[F] * n, cn); sc = np.abs(np.kron(born[F] * n, np.eye(3))).max()
                            w = max(w, np.abs(X - Y).max() / sc)
                            bad = max(bad, np.abs(X - np.kron(born[F] * n2, cn)).max() / sc)
                            badc = max(badc, np.abs(X - np.kron(born[F] * n, colour(cp[::-1], lab))).max() / sc)
                print('     %s, gluon order %s: %.1e   (controls: eta reversed %.1e, colour order reversed %.1e)' % (name, perm, w, bad, badc))
                ok &= w < 1e-10
    return ok


def part3():
    """The pole l2 = 0 where the left quark leg k = x - l1 - l2 is small.  Amplitude tanh(l2 A(k)), A(k) = Hoelder constant at
    margin k: allowed by `holder_gluon` for every A (B161).  Integral over 0 < k < .5, |l2| < 1 of tanh(l2 A(k)) / (l2 - i eta)."""
    print('3. B161: int dk dl2 tanh(l2 A(k)) / (l2 - i eta), real part, Hoelder constant A(k) at quark margin k')
    u = np.linspace(-60, 0, 6001); du = u[1] - u[0]                               # u = ln l2, far below every eta used
    k = np.exp(np.linspace(np.log(1e-3), np.log(.5), 1200)); wk = k * (np.log(k[1]) - np.log(k[0]))
    for name, lnA in (('k^-1', -np.log(k)), ('k^-4', -4 * np.log(k)), ('exp(1/k^2)', k ** -2.)):
        th = np.tanh(np.exp(np.minimum(u[None, :] + lnA[:, None], 5)))
        v = [float((2 * (th * np.exp(2 * u) / (np.exp(2 * u) + e * e)).sum(1) * du * wk).sum()) for e in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12)]
        print('   A = %-11s eta = 1e-2, 1e-4, ... 1e-12:  %s' % (name, '  '.join('%7.3f' % x for x in v)))
    print('   int dk dl2 l2 (k^2 + l2^2)^(a - 3/2) / (l2 - i eta), real part: decay exponent a in both legs, Hoelder constant a power of 1/k')
    k = np.exp(np.linspace(-32, 0, 3201)); wk = k * .01; u = np.linspace(-32, 0, 3201); l = np.exp(u)
    for a in (.75, .25):
        v = [float((2 * l * l * (k[:, None] ** 2 + l * l) ** (a - 1.5) / (l * l + e * e) * wk[:, None] * l * .01).sum()) for e in (1e-2, 1e-4, 1e-6, 1e-8)]
        print('   a = %.2f  eta = 1e-2 ... 1e-8:  %s' % (a, '  '.join('%10.3f' % x for x in v)))


def part4():
    """B162: at l1+ = l2+ = 0 one combination nu of the minus components is free.  Amplitude (1 + |nu|)^-a exp(-nu^2 (l1^2 + l2^2)):
    decay in the leg virtualities, Hoelder exponent a at zero plus momentum.  Its nu integral is J ~ (l1^2 + l2^2)^((a - 1)/2)."""
    print('4. B162: pole integral of J(l1, l2) = int dnu of the amplitude, a = 1/2, cutoff exp(-l1^2 - l2^2); with J = 1 for comparison')
    for name, same in (('both left', True), ('one per side', False)):
        for lab, J in (('a = 1/2', lambda a, b: (a * a + b * b) ** -.25), ('J = 1', lambda a, b: 1 + 0 * a)):
            v = []
            for e in (1e-1, 1e-2, 1e-3):
                L = math.asinh(5 / e); x = np.linspace(-L, L, 2400); g = e * np.sinh(x); w = e * np.cosh(x) * (x[1] - x[0])
                s_, t_ = g[:, None], g[None, :]
                a = s_ - t_ if same else s_
                k = 1 / ((s_ - 1j * e) * (t_ - (1 if same else -1) * 1j * e))
                v.append(complex((k * J(a, t_) * np.exp(-a * a - t_ * t_) * w[:, None] * w[None, :]).sum()))
            print('   %-13s %-12s eta = 1e-1, 1e-2, 1e-3:  %s' % (name, lab, '  '.join('%10.3f %+10.3fi' % (z.real, z.imag) for z in v)))


if __name__ == '__main__':
    a = part1(); b = part2(); part3(); part4()
    print('all checks passed' if a and b else 'MISMATCH'); sys.exit(not (a and b))
