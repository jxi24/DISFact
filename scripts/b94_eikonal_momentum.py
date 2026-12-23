#!/usr/bin/env python3
"""B94 (Wilson-line gluons from the quark chain): one-loop quark-in-quark PDF with the evaluator's rules (stdlib only).

Target quark P = (P+ = 1, 0, 0_T).  Every half-edge momentum is `propMom`: out of its vertex; the cut Wilson line
carries xi P+ from left to right.  Vertices +-i g gamma^mu, +-i g n^mu (left/right), propagators +-i k/(k^2 +- i0),
-+i g_{mu nu}/(l^2 +- i0), +-i/(p +- i eta); cut gluon -g_{mu nu} 2 pi delta+(l^2).  Tree value: delta(1 - xi).
Denominator momentum p of the uncut Wilson segment:
  (a) routed: plus momentum out of the operator-side end of the segment;
  (b) gluon only: `propMom` of the gluon half-edge at the Wilson line (left) / at the other end (right).
All results are coefficients of (alpha_s/2 pi) C_F Int d lT^2/lT^2, i.e. of the UV pole.
"""
import functools
import math

from b94_two_emissions import MET, gamma, hard_one, mul, scale, slash, vec

NP = slash(vec(0, 1, 0))      # n-slash = gamma^+
P = vec(1, 0, 0)


def tr(*Ms):
    M = mul(*Ms)
    return sum(M[a][a] for a in range(4))


def prop(left, p, eta):
    return 1j / (p + 1j * eta) if left else -1j / (p - 1j * eta)


# (graph, side of the Wilson vertex): plus momenta out of [segment's operator end, gluon end the rule (b) reads]
def seg_mom(kind, left, l):
    k = 1 - l
    if kind == 'virtual':           # left: k enters the operator, l enters the line; right: reversed flow
        return (k, -l) if left else (-k, -l)
    return (1.0, l) if left else (-1.0, l)   # real: the line emits (left) / absorbs (right) the cut gluon l


def gauss(n):
    xs = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(60):
            p0, p1 = 1.0, x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / dp
        xs.append((x, 2 / ((1 - x * x) * dp * dp)))
    return xs


GL, GP = gauss(24), gauss(6)   # contour, panels


def lminus(l, contour=False):
    """Int dl^- N/(l^2 (P-l)^2) at lT^2 = 1, 0 < l < 1: residue at l^2 = 0 (lower half plane), or, as a check, the
    contour rotated by +pi/2 (allowed by the Feynman i0)."""
    def f(lm):
        k = [a - b for a, b in zip(P, vec(l, lm, 1.0))]
        return tr(scale(.5, slash(P)), scale(.5, NP), slash(k), NP) / (-2 * (1 - l) * lm - 1)
    if contour:
        return sum(w * math.pi / 2 / math.cos(x * math.pi / 2) ** 2 * 1j * f(1j * math.tan(x * math.pi / 2))
                   / (2j * l * math.tan(x * math.pi / 2) - 1) for x, w in GL)
    return -2j * math.pi * f(1 / (2 * l)) / (2 * l)


@functools.lru_cache(None)
def virtual(left, l, rule, eta):
    """d/dl of the virtual graph; 0 outside 0 < l < 1 (both l^- poles on one side)."""
    if not 0 < l < 1:
        return 0
    A = (1j * 1j) * 1j * (-1j) * lminus(l)      # vertices, quark, gluon (left)
    if not left:
        A = A.conjugate()
    p = seg_mom('virtual', left, l)[rule]
    # d^4l/(2 pi)^4 = dl+ dl- pi dlT^2/(2 pi)^4, in units of 1/(8 pi^2)
    return A * prop(left, p, eta) * math.pi / (2 * math.pi) ** 4 * 8 * math.pi ** 2


@functools.lru_cache(None)
def real(left, xi, rule, eta):
    """Real graph with the Wilson vertex on the side `left`, density in xi (l+ = 1 - xi), 0 < xi < 1."""
    l, lT2 = 1 - xi, 1.0
    k = [a - b for a, b in zip(P, vec(l, lT2 / (2 * l), lT2 ** 0.5))]
    k2 = sum(MET[m] * k[m] ** 2 for m in range(4))
    num = tr(scale(.5, slash(P)), scale(.5, NP), slash(k), NP)
    quark = (-1j if left else 1j) / k2      # the chain is on the other side
    A = (1j * -1j) * quark * (-1) * num
    p = seg_mom('real', left, l)[rule]
    return A * prop(left, p, eta) / (2 * l) * math.pi / (2 * math.pi) ** 3 * 8 * math.pi ** 2


@functools.lru_cache(None)
def rung(xi):
    l, lT2 = 1 - xi, 1.0
    k = [a - b for a, b in zip(P, vec(l, lT2 / (2 * l), lT2 ** 0.5))]
    k2 = sum(MET[m] * k[m] ** 2 for m in range(4))
    K = slash(k)
    s = sum(-MET[m] * tr(gamma(m), scale(.5, slash(P)), gamma(m), K, scale(.5, NP), K) for m in range(4))
    return s / k2 ** 2 / (2 * l) * math.pi / (2 * math.pi) ** 3 * 8 * math.pi ** 2


def integ(f, n=60):
    """Int_0^1 f, panels refined geometrically towards 1."""
    pts = [0.0] + [1 - 2.0 ** -j for j in range(1, n)]
    return sum(w * (b - a) / 2 * f((a + b) / 2 + (b - a) / 2 * x)
               for a, b in zip(pts, pts[1:]) for x, w in GP)


def main():
    names = {0: '(a) routed', 1: '(b) gluon only'}
    print('l^- integral, residue against rotated contour: %.0e' % max(
        abs(lminus(l) / lminus(l, True) - 1) for l in (0.2, 0.5, 0.8)))
    print('kernel at z < 1: Wilson real left, real right, rung, sum; target (1+z^2)/(1-z)')
    for r in (0, 1):
        for z in (0.2, 0.5, 0.9):
            a, b, c = real(True, z, r, 0), real(False, z, r, 0), rung(z)
            print('  %-15s z=%.1f  %8.4f %8.4f %8.4f %8.4f ; %8.4f' % (names[r], z, a.real, b.real, c.real, (a + b + c).real,
                                                                      (1 + z * z) / (1 - z)))
    print('virtual integrand at l+ = 1 - alpha: left, right; Collins (9.11), per side: -alpha/(1-alpha)')
    for r in (0, 1):
        for al in (0.2, 0.5, 0.9):
            a, b = virtual(True, 1 - al, r, 0), virtual(False, 1 - al, r, 0)
            print('  %-15s alpha=%.1f  %8.4f %8.4f ; %8.4f' % (names[r], al, a.real, b.real, -al / (1 - al)))
    print('smooth test functions: Int [real T(z) + virtual T(1)] + Z2 term -T(1)/2, against Int (1+z^2)/(1-z) [T(z)-T(1)]')
    tests = {'1': lambda z: 1.0, 'z': lambda z: z, 'z^3': lambda z: z ** 3, 'exp(-2z)': lambda z: math.exp(-2 * z),
             'cos(3z)': lambda z: math.cos(3 * z)}
    for r in (0, 1):
        for name, T in tests.items():
            f = lambda z: rung(z) * T(z) + sum(real(s, z, r, 1e-9) * T(z) + virtual(s, 1 - z, r, 1e-9) * T(1)
                                               for s in (True, False))
            got = integ(f, 26) - T(1) / 2
            want = integ(lambda z: (1 + z * z) / (1 - z) * (T(z) - T(1)), 26)
            print('  %-15s %-9s %10.6f (imag %.0e) ; %10.6f' % (names[r], name, got.real, abs(got.imag), want))
    print('rapidity divergence: Int_0^{1-c} of [real, virtual] (Wilson graphs, both sides)')
    for r in (0, 1):
        for c in (4, 8, 12):
            R = integ(lambda z: sum(real(s, z, r, 0) for s in (True, False)).real if z < 1 - 2.0 ** -c else 0, c + 1)
            V = integ(lambda z: sum(virtual(s, 1 - z, r, 0) for s in (True, False)).real if z < 1 - 2.0 ** -c else 0, c + 1)
            print('  %-15s c=2^-%-2d real %9.4f virtual %9.4f sum %9.1e' % (names[r], c, R, V, R + V))
    print('DIS side, k = 2: K gluon from the chain on the struck line (/n.l) against vertex x Wilson propagator')
    for r in (0, 1):
        worst = 0.0
        for kind in ('virtual', 'real'):
            for left in (True, False):
                for l in (0.2, 0.5, 0.9):
                    mom = seg_mom(kind, left, l)
                    g = -mom[1] if left else mom[1]     # out of the far end, as for the target gluons (B76)
                    h, _ = hard_one(left, g)
                    w = (1j if left else -1j) * 1.7 * prop(left, mom[r], 0)
                    worst = max(worst, abs(h - w) / abs(h))
        print('  %-15s max rel. mismatch %.1e' % (names[r], worst))


if __name__ == '__main__':
    main()
