#!/usr/bin/env python3
"""B102: checks of the new rules (NOTES/design-dimreg-limit.md).  Standard library only.
Run: python3 -B scripts/b102_limit_and_loops.py

1. PDF graphs, new rule: hard direction c integrated at fixed target legs, along the pinned cut Wilson line if c touches it.
   Routing, directions and pins are transliterated (r2_rapidity_check.route); all 120 vertex labellings.
2. One-loop quark kernel for an off-shell leg k and a random target matrix M: coefficient of dl_T^2/l_T^2.
3. Sum of all graphs, tested on a smooth f0, as a function of eps on both sides of 0.
4. DIS region term T_{T,x}, real cut, with the rules of [GE.E14m], [GE.E29b], [GE.E29d] as they stand.
"""
import cmath
import itertools
import math
import random

from b94_two_emissions import MET, gamma, mul, scale, slash, vec
from r2_rapidity_check import DIS, PDF, build, cgamma, logint, route, unit_int

random.seed(3)
NP = slash(vec(0, 1, 0))


def tr(*Ms):
    M = mul(*Ms)
    return sum(M[a][a] for a in range(4))


# ---------------------------------------------------------------- 1
def directions(g, c, n):
    vid, vtx = g[0], g[1]
    unit = lambda *t: tuple(sum(s for k, s in t if k == j) for j in range(n))
    cands = [unit((j, 1)) for j in range(n)]
    cands += [unit((j, 1), (k, s)) for j in range(n) for k in range(j + 1, n) for s in (-1, 1)]
    tl = [h for h in range(len(vtx)) if vtx[h] == vid['T']]
    return tl, [d for d in cands if all(sum(a * b for a, b in zip(c[h], d)) == 0 for h in tl)]


def part1():
    print('1. new rule, 120 vertex labellings, random half-edge labels')
    for name, spec in PDF.items():
        bad, pinned = 0, 0
        for vp in itertools.permutations(range(5)):
            hp = list(range(2 * len(spec[2].split(','))))
            random.shuffle(hp)
            g = build(spec, vp, hp)
            vid, vtx, pair, field, side = g
            c, _, coord, cut, cw, n = route(g, False)
            tl, dirs = directions(g, c, n)
            if len(dirs) != 1:
                bad += 1
                continue
            d = dirs[0]
            pins = [k for k in range(n) if cw[coord[k]]]
            js = [k for k in pins if d[k]] or [k for k in range(n) if d[k]]
            j = js[0]
            isp = j in pins
            pinned += isp
            o = 1 - j
            # line momentum as a function of (b, x): l_o = b + c_o c_j x, l_j = x
            lin = lambda h: (c[h][o], c[h][j] + c[h][o] * d[o] * d[j])
            glu = next(h for h in range(len(vtx)) if field[h] == 'g' and side[vtx[h]] == 1)      # leaves the left side / v
            leg = next(h for h in tl if vtx[pair[h]] == vid['v'])                                 # k, out of the target
            ok = all(lin(h)[1] == 0 for h in tl) and abs(lin(leg)[0]) == 1                        # x-independent legs
            ok &= abs(lin(leg)[0] * lin(glu)[1] - lin(leg)[1] * lin(glu)[0]) == 1                 # Jacobian of (b, x) -> (k, l)
            ok &= abs(sum(a * b for a, b in zip(c[glu], d))) == 1                                 # l_reg on the gluon, once
            if name != 'virtual Wilson L':
                w = next(h for h in range(len(vtx)) if cw[h] and side[vtx[h]] == 1)
                ok &= isp and lin(w) == (0, 1) and tuple(a - b for a, b in zip(lin(leg), lin(glu))) == (0, 1)  # l = k - p
            else:
                ok &= not isp and set(js) and lin(leg)[1] == 0
            bad += not ok
        print('   %-17s failures %d, hard variable is the pinned cut Wilson line in %d of 120' % (name, bad, pinned))
        assert bad == 0


# ---------------------------------------------------------------- 2
def add(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def coeff(kind, y, k, M, lT, ang=8):
    """l_T^2 x integrand at l^2 = 0, l^+ = y k^+, over tr(M n/2), averaged over the angle; times k^+ for real graphs.
    Units (alpha_s/2 pi) C_F, density in l^+ (real) or in y (virtual, per side)."""
    s = 0
    for a in range(ang):
        ph = 2 * math.pi * (a + .3) / ang
        l = vec(y * k[0], lT * lT / (2 * y * k[0]), lT * math.cos(ph))
        l = list(l)
        kv = list(vec(k[0], k[1], k[2]))
        l[2] = lT * math.sin(ph)
        r = [u - v for u, v in zip(kv, l)]
        r2 = sum(MET[m] * r[m] ** 2 for m in range(4))
        R = slash(r)
        born = tr(M, scale(.5, NP))
        if kind == 'rung':
            v = -sum(MET[m] * tr(M, gamma(m), R, scale(.5, NP), R, gamma(m)) for m in range(4)) / r2 ** 2 / (2 * y * k[0])
        elif kind == 'realL':          # Wilson vertex left, chain vertex right
            v = -tr(M, scale(.5, NP), R, NP) / r2 / (y * k[0]) / (2 * y * k[0])
        elif kind == 'realR':
            v = -tr(M, NP, R, scale(.5, NP)) / r2 / (y * k[0]) / (2 * y * k[0])
        else:                          # virtual: residue at l^2 = 0; opposite sign, density in y
            v = tr(M, scale(.5, NP), R, NP) / r2 / (y * k[0]) / (2 * y * k[0]) * k[0]
        s += v / born * lT * lT * (1 if kind == 'virt' else k[0])
    return s / ang


def part2():
    print('2. kernel at z = 1 - y, off-shell k (k_T, k^- nonzero), random complex 4x4 target matrix; l_T = 1e5')
    worst = 0
    for y in (.1, .5, .8):
        z = 1 - y
        for _ in range(3):
            M = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(4)] for _ in range(4)]
            k = (random.uniform(.3, .9), -random.uniform(.5, 2), random.uniform(-1, 1))
            v = {q: coeff(q, y, k, M, 1e5) for q in ('realL', 'realR', 'rung', 'virt')}
            want = dict(realL=z / y, realR=z / y, rung=y, virt=-z / y)
            worst = max([worst] + [abs(v[q] - want[q]) for q in v])
            sm = v['realL'] + v['realR'] + v['rung']
            worst = max(worst, abs(sm - (1 + z * z) / (1 - z)))
        print('   z=%.1f real L %.5f, real R %.5f, rung %.5f, sum %.5f ; (1+z^2)/(1-z) = %.5f; virtual/side %.5f' % (
            z, v['realL'].real, v['realR'].real, v['rung'].real, sm.real, (1 + z * z) / (1 - z), v['virt'].real))
    print('   worst deviation %.1e' % worst)
    assert worst < 1e-3


# ---------------------------------------------------------------- 3
def F(k):
    return (k * (1 - k)) ** 2 * 16 if 0 < k < 1 else 0.


def part3():
    print('3. all graphs at xi, eta -> 0 taken at Re eps < 0, closed forms in eps; V = -k^2 = 1.3')
    V = 1.3
    for xi in (.2, .35, .7):
        want = unit_int(lambda y, z: (1 + z * z) / y * ((F(xi / z) / z if y < 1 - xi else 0) - F(xi)), 1 - xi)
        want -= F(xi) * logint(lambda z: (1 + z * z) / (1 - z), xi)

        def total(e):
            w = unit_int(lambda y, z: y ** (-1 - e) * z ** (1 - e) * (F(xi / z) / z - F(xi)), 1 - xi)
            w -= F(xi) * logint(lambda z: z ** (1 - e) * (1 - z) ** (-1 - e), xi)
            r = unit_int(lambda y, z: y ** (1 - e) * z ** (-e) * F(xi / z) / z, 1 - xi)
            return cgamma(e) * V ** (-e) * (2 * w + r) - F(xi) / (2 * e)
        out = [e * total(e) for e in (-1e-2, -1e-3, -1e-4, 1e-4j, 1e-4)]
        print('   xi=%.2f eps*sum at eps=-1e-2,-1e-3,-1e-4,1e-4i,1e-4: %s ; [(1+z^2)/(1-z)]_+ x f0 = %.6f' % (
            xi, ' '.join('%.6f' % complex(o).real for o in out), want))
        assert abs(out[2] - want) < 2e-3 and abs(out[4] - want) < 2e-3
    print('   single real graph alone: eps^2 * value -> %s (double pole, cancels in the sum)' % ' '.join(
        '%.4f' % (e * e * cgamma(e) * V ** (-e) * unit_int(lambda y, z: y ** (-1 - e) * z ** (1 - e) * F(.35 / z) / z, .65)).real
        for e in (-.02, -.01)))


# ---------------------------------------------------------------- 4
def bump(u):
    return math.exp(-1 / (1 - u * u)) if abs(u) < 1 else 0.


KM = [(-1.5 + .5 * (i + .5) / 100 - .25, .005) for i in range(100)]        # k^- in (-1.75, -1.25)
B = lambda m: bump((m + 1.5) / .25)


def inner(kap, lp, e, X=.35, qm=10.):
    """l_T integral at fixed coordinate kap = l_k^+ and l^+ (k_T = 0), blob at (khat^+ = l^+ + X, k^-_exact), slope factor included."""
    Kp = kap - X - lp
    D = (1 / lp + 1 / Kp) / 2                                   # k^- = D l_T^2 - q^-
    if D == 0:
        return 0
    kh, s = lp + X, 0
    for m, w in KM:
        t = (m + qm) / D                                        # l_T^2
        if t > 0:
            s += w * B(m) * t ** (-e) / abs(D) * t / (2 * Kp ** 2) / (kh * t / lp - 2 * m * X) / 2
    return s


def part4():
    print('4. DIS T_{T,x}, real cut.  Evaluator order: l_T at fixed l_k^+, then int dl_k^+.  PDF order: l_T at fixed k^-, then int dk^-.')
    lp, X = .2, .35
    print('4a. inner integral near l_k^+ = -q^+ = X: local exponent of |l_k^+ - X|')
    for e in (.2, .1, -.1, -.2):
        a, b = inner(X - 1e-6, lp, e), inner(X - 1e-7, lp, e)
        print('    eps %5s exponent %.4f (integrable iff > -1)' % (e, math.log(a / b) / math.log(10)))
        assert abs(math.log(a / b) / math.log(10) - (e - 1)) < 1e-2
    print('4b. outer integral over l_k^+ with |l_k^+ - X| > c against the PDF order (k^- fixed, l_T continued in eps)')
    for e in (.2, .1, -.1, -.2):
        pdf = sum(w * B(m) * (lp / (lp + X)) * (-2 * m * X * lp / (lp + X)) ** (-e) for m, w in KM) * math.pi / math.sin(math.pi * e) / 2
        out = []
        for c in (1e-4, 1e-8, 1e-12, 1e-24):
            # l_k^+ < X: u = X - l_k^+ from c to infinity; l_k^+ > X + l^+ (K^+ > 0): v = K^+ from 0 to infinity
            n = 60
            us = lambda lo, hi: [(math.exp(lo + (hi - lo) * (i + .5) / n / 8), (hi - lo) / n / 8) for i in range(8 * n)]
            I = sum(h * u * inner_u(u, lp, e) for u, h in us(math.log(c), math.log(1e6)))
            I += sum(h * v * inner(X + lp + v, lp, e) for v, h in us(math.log(1e-9), math.log(1e6)))
            out.append(I)
        print('    eps %5s c = 1e-4, 1e-8, 1e-12, 1e-24: %s ; PDF order %.4f' % (e, ' '.join('%.4g' % o for o in out), pdf))
        if e == .2:
            assert abs(out[-1] / pdf - 1) < 1e-2
        if e < 0:
            assert out[-1] > 100 * abs(pdf)
    print('4c. l^+ range.  Breakpoints are taken at the coordinate l_k^+; the support is that of khat^+: 0 < l^+ < (1-x)P^+ (real,')
    print('    khat^+ = l^+ + xP^+), 0 < l^+ < xP^+ (virtual, khat^+ = xP^+).  Gluon as hard loop; fraction of support covered')
    for name, top in (('real interference', 1 - X), ('virtual vertex', X)):
        spec, cov, labs = DIS[name], {}, 0
        for vp in itertools.permutations(range(5)):
            hp = list(range(12))
            random.shuffle(hp)
            g = build(spec, vp, hp)
            vid, vtx, pair, field, side = g
            c, q, coord, cut, cw, n = route(g, True)
            tl, dirs = directions(g, c, n)
            assert len(dirs) == 1
            j = next(k for k in range(n) if dirs[0][k])
            if field[coord[j]] != 'g':
                continue                                        # B94 item 4 labellings
            labs += 1
            sg = 1 if vtx[coord[j]] == vid['v'] else -1         # physical l^+ (out of v) = sg * coordinate
            o = 1 - j
            leg = next(h for h in tl if vtx[pair[h]] == vid['v'])
            for _ in range(200):
                kap, lphys = random.uniform(-1, 2), random.uniform(0, top)
                if name == 'real interference' and X < kap < X + lphys:
                    continue                                    # k^- + q^- < 0 there
                key = 'l_k^+ < xP^+' if kap < X else 'l_k^+ > xP^+'
                l = [0, 0]
                l[o] = kap * c[leg][o]
                z = lambda h: sum(c[h][k] * l[k] for k in range(n)) + q[h] * -X
                bps = [-z(h) / c[h][j] for h in range(len(vtx)) if c[h][j]]
                cov.setdefault(key, []).append(min(bps) < sg * lphys < max(bps))
        print('    %-18s %d labellings: %s' % (name, labs, ', '.join('%s: %.2f' % (k, sum(v) / len(v)) for k, v in sorted(cov.items()))))


def inner_u(u, lp, e, qm=10., X=.35):
    """inner() at l_k^+ = X - u without cancellation: K^+ = -(l^+ + u), D = u/(2 l^+ (l^+ + u))."""
    Kp, D, kh, s = -(lp + u), u / (2 * lp * (lp + u)), lp + X, 0
    for m, w in KM:
        t = (m + qm) / D
        s += w * B(m) * t ** (-e) / D * t / (2 * Kp ** 2) / (kh * t / lp - 2 * m * X) / 2
    return s


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
