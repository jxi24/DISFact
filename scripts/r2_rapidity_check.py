#!/usr/bin/env python3
"""R2 / B102: does the eta -> 0+ limit of the k = 2 dim-reg values exist?  Standard library only.
Run: python3 -B scripts/r2_rapidity_check.py

Part 1 transliterates [GE.7a]-[GE.7l], orientWilson, hardDirs [GE.E27d], hardShape [GE.E27g] and breakpoints [GE.E29b]
and compares the breakpoint range of the hard loop with the support of the cut thetas.
Parts 2-4 evaluate the l^+ integrals at finite eta, after the l^- residue and the l_T integral in 2 - 2 eps dimensions
(int d^{2-2e}l/(l^2 + m^2) ~ Gamma(e) m^{-2e}), y = l^+/k^+, V = -k^2 > 0, common factors dropped.
"""
import cmath
import itertools
import math
import random

random.seed(1)

# ---------------------------------------------------------------- part 1: routing and breakpoints
# vertices by name; edges (a, b, field, plus-flow test only through the routing)
PDF = {'virtual Wilson L': ('T,L,R,W,v', dict(L=1, R=0, W=1, v=1),
                            'T-v q,v-L q,R-T q,L-W e,W-R e,v-W g'),
       'real Wilson': ('T,L,R,W,v', dict(L=1, R=0, W=0, v=1), 'T-v q,v-L q,R-T q,L-W e,W-R e,v-W g'),
       'rung': ('T,L,R,u,v', dict(L=1, R=0, u=0, v=1), 'T-v q,v-L q,R-u q,u-T q,L-R e,v-u g')}
DIS = {'virtual vertex': ('T,A,B,u,v', dict(A=1, B=0, u=1, v=1), 'T-v q,v-A q,A-u q,u-B q,B-T q,v-u g'),
       'real interference': ('T,A,B,u,v', dict(A=1, B=0, u=0, v=1), 'T-v q,v-A q,A-u q,u-B q,B-T q,v-u g'),
       'rung': ('T,A,B,u,v', dict(A=1, B=0, u=0, v=1), 'T-v q,v-A q,A-B q,B-u q,u-T q,v-u g')}


def build(spec, vperm, hperm):
    names, side, edges = spec
    names = names.split(',')
    vid = {n: vperm[i] for i, n in enumerate(names)}
    nH = 2 * len(edges.split(','))
    vtx, pair, field = [0] * nH, [0] * nH, [''] * nH
    for i, e in enumerate(edges.split(',')):
        ends, f = e.split()
        a, b = ends.split('-')
        h, k = hperm[2 * i], hperm[2 * i + 1]
        vtx[h], vtx[k], pair[h], pair[k], field[h], field[k] = vid[a], vid[b], k, h, f, f
    return vid, vtx, pair, field, {vid[n]: s for n, s in side.items()}


def route(g, dis):
    vid, vtx, pair, field, side = g
    nV, nH, T = 5, len(vtx), vid['T']
    cut = [T not in (vtx[h], vtx[pair[h]]) and side[vtx[h]] != side[vtx[pair[h]]] for h in range(nH)]
    att = [T in (vtx[h], vtx[pair[h]]) for h in range(nH)]
    cw = [cut[h] and field[h] == 'e' for h in range(nH)]
    root = min(vid['A'], vid['B']) if dis else 0

    def bfs(allowed, up):
        up = dict(up)
        for _ in range(nV):
            for h in range(nH):
                if allowed(h) and vtx[h] not in up and vtx[pair[h]] in up:
                    up[vtx[h]] = h
        return up
    up = bfs(lambda h: not att[h] and not cw[h], {root: None})
    if any(cw):
        up = bfs(lambda h: not cw[h], up)
    up = bfs(lambda h: True, up)
    tree = {h for h in up.values() if h is not None}
    chords = [h for h in range(nH) if h < pair[h] and h not in tree and pair[h] not in tree]
    n = len(chords)
    cc = lambda h, j: 1 if chords[j] == h else -1 if chords[j] == pair[h] else 0

    def path(u):
        p = [u]
        while up[u] is not None:
            u = vtx[pair[up[u]]]
            p.append(u)
        return p
    sub = lambda v, j: sum(-cc(h, j) for h in range(nH) if v in path(vtx[h]))
    c = [[sub(vtx[h], j) if up[vtx[h]] == h else -sub(vtx[pair[h]], j) if up[vtx[pair[h]]] == pair[h] else cc(h, j)
          for j in range(n)] for h in range(nH)]
    coord = list(chords)
    for j in range(n):                                       # orientWilson
        if cw[coord[j]] and not side[vtx[coord[j]]]:
            coord[j] = pair[coord[j]]
            for h in range(nH):
                c[h][j] *= -1
    for v in range(nV):
        assert all(sum(c[h][j] for h in range(nH) if vtx[h] == v) == 0 for j in range(n))
    # q flows from A (left photon) to B off the target
    q = [0] * nH
    if dis:
        side_v = {vid['A']: 1, vid['B']: -1}
        par = bfs(lambda h: not att[h], {root: None})
        def qpath(u):
            p = [u]
            while par.get(u) is not None:
                u = vtx[pair[par[u]]]
                p.append(u)
            return p
        for v, h in par.items():
            if h is not None:
                s = sum(x for u, x in side_v.items() if v in qpath(u))
                q[h], q[pair[h]] = s, -s
    return c, q, coord, cut, cw, n


def shape(g, dis):
    vid, vtx, pair, field, side = g
    c, q, coord, cut, cw, n = route(g, dis)
    unit = lambda *t: tuple(sum(s for k, s in t if k == j) for j in range(n))
    cands = [unit((j, 1)) for j in range(n)]
    cands += [unit((j, 1), (k, s)) for j in range(n) for k in range(j + 1, n) for s in (-1, 1)]
    tl = [h for h in range(len(vtx)) if vtx[h] == vid['T']]
    dirs = [d for d in cands if all(sum(a * b for a, b in zip(c[h], d)) == 0 for h in tl)]
    if len(dirs) != 1:
        return 'other'
    js = [k for k in range(n) if dirs[0][k] and not cw[coord[k]]]
    if not js:
        return 'other'
    j, hit, tot = js[0], 0, 0
    qp, Pp = -0.3, 1.0
    for _ in range(3000):                                    # support of the cut thetas and 0 < k^+ < P^+
        l = [random.uniform(-1.5, 1.5) for _ in range(n)]
        for k in range(n):
            if cw[coord[k]]:
                l[k] = random.uniform(0.05, 0.95)            # pinPlus: xi P^+
        pl = lambda h, l=l: sum(a * b for a, b in zip(c[h], l)) + q[h] * qp
        phys = all(pl(h) > 0 for h in range(len(vtx)) if cut[h] and side[vtx[h]] and field[h] != 'e')
        legs = [abs(pl(h)) for h in tl]
        if not phys or max(legs) > Pp:
            continue
        l0 = [0 if k == j else x for k, x in enumerate(l)]
        bps = [-pl(h, l0) / c[h][j] for h in range(len(vtx)) if c[h][j]]
        tot += 1
        hit += min(bps) < l[j] < max(bps)
    if not any(c[h][j] and cut[h] for h in range(len(vtx))):
        return 'virtual loop (l^- residues vanish outside the range)'
    return 'inside' if hit == tot else 'outside' if hit == 0 else 'mixed(%d/%d)' % (hit, tot)


def part1():
    print('1. shape of the hard loop over all 120 vertex labellings (random half-edge labels), and whether the support of the')
    print('   cut thetas lies inside the breakpoint range. "other": value 0. "outside": every endpoint interval sees 0.')
    for tag, fam, dis in (('PDF', PDF, False), ('DIS', DIS, True)):
        for name, spec in fam.items():
            cnt = {}
            for vp in itertools.permutations(range(5)):
                hp = list(range(2 * len(spec[2].split(','))))
                random.shuffle(hp)
                g = build(spec, vp, hp)
                key = ('target is vertex 0' if vp[0] == 0 else 'target not vertex 0') + ': ' + shape(g, dis)
                cnt[key] = cnt.get(key, 0) + 1
            print('   %s %-18s %s' % (tag, name, cnt))


# ---------------------------------------------------------------- quadrature
def gauss(n):
    xs = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - .25) / (n + .5))
        for _ in range(60):
            p0, p1 = 1., x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / dp
        xs.append((x, 2 / ((1 - x * x) * dp * dp)))
    return xs


GL = gauss(20)


def logint(f, top, decades=60):
    """int_0^top f(y) dy in log y, panels of one unit."""
    s, L = 0, math.log(top)
    for i in range(int(decades * 2.3)):
        for x, w in GL:
            y = math.exp(L - i - (1 - x) / 2)
            s += w / 2 * y * f(y)
    return s


def unit_int(f, top=1.):
    """f(y, 1 - y); both ends resolved."""
    h = top / 2
    return logint(lambda y: f(y, 1 - y), h) + logint(lambda z: f(top - z, 1 - top + z), h)


def cgamma(z):
    z = complex(z)
    if z.real < .5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1 - z))
    g = [676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905,
         -.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]
    z -= 1
    x = .99999999999980993 + sum(c / (z + i + 1) for i, c in enumerate(g))
    t = z + 7.5
    return math.sqrt(2 * math.pi) * t ** (z + .5) * cmath.exp(-t) * x


def beta(a, b):
    return cgamma(a) * cgamma(b) / cgamma(a + b)


# ---------------------------------------------------------------- parts 2-4
EPS = (-.2, -.1, -.1 + .2j, .2j, .1, .2, .1 + .2j)
ETAS = (1e-4, 1e-8, 1e-12, 1e-16)
V = 1.3


def virt(e, eta, a=1.):
    """left virtual Wilson graph (sign and factors dropped); right = complex conjugate rule.  a: scale of the eikonal i0.
    a = 1: PDF, 1/(-l^+ + i eta).  a = 1/(2 q^-): region term T_{T,x}, struck line -2 q^- l^+ + i eta."""
    return unit_int(lambda y, z: z * (y * z * V - 1j * eta) ** (-e) / (y - 1j * a * eta))


def part2():
    print('\n2a. residue identity: -y D(k-l) = (l_T - y k_T)^2 + y(1-y)V - i eta at l^2 = -i eta')
    w = 0
    for _ in range(200):
        kp, km, kt, lt, y, eta = .7, random.uniform(-2, 0), random.uniform(-1, 1), random.uniform(-3, 3), random.random(), .01
        lp = y * kp
        lm = (lt * lt - 1j * eta) / (2 * lp)
        D = 2 * (kp - lp) * (km - lm) - (kt - lt) ** 2 + 1j * eta
        w = max(w, abs(-y * D - ((lt - y * kt) ** 2 + y * (1 - y) * (kt * kt - 2 * kp * km) - 1j * eta)))
    print('    worst %.1e' % w)
    assert w < 1e-10
    print('2b. virtual Wilson graph I(eta) (Gamma(eps) dropped); I0 = V^-eps B(-eps, 2-eps); last column (I-I0) eta^eps at the last two eta')
    for a, tag in ((1., 'PDF, eikonal i0 = eta'), (.05, 'DIS T_{T,x}, struck line, q^- = 10')):
        print('    ' + tag)
        for e in EPS:
            I0 = V ** (-e) * beta(-e, 2 - e)
            I = [virt(e, t, a) for t in ETAS]
            r = [(x - I0) * t ** e for x, t in zip(I, ETAS)]
            print('     eps %-10s |I-I0|: %s   %.4f%+.4fi  %.4f%+.4fi' % (
                e, ' '.join('%.2e' % abs(x - I0) for x in I), r[-2].real, r[-2].imag, r[-1].real, r[-1].imag))
            if complex(e).real < 0:
                assert abs(I[-1] - I0) < abs(I[0] - I0) * .1
            assert abs(r[-1] - r[-2]) < 1e-3 * abs(r[-1])
    print('2c. left + right (2 Re at real eps): growth survives')
    for e in (.1, .2):
        print('     eps %s: %s' % (e, ' '.join('%.4g' % (2 * virt(e, t).real) for t in ETAS)))


def F(k):
    return (k * (1 - k)) ** 2 * 16 if 0 < k < 1 else 0.


def part3():
    print('\n3. real + virtual at fixed xi (intended real graph, support included), smooth F(k^+); Gamma(eps) dropped')
    xi = .35
    for e in EPS:
        S0 = V ** (-e) * unit_int(lambda y, z: y ** (-1 - e) * z ** (1 - e) * ((F(xi / z) / z if y < 1 - xi else 0) - F(xi)), 1 - xi)
        S0 -= V ** (-e) * F(xi) * logint(lambda z: z ** (1 - e) * (1 - z) ** (-1 - e), xi)
        out = []
        for t in ETAS:
            R = unit_int(lambda y, z: F(xi / z) * (y * z * V - 1j * t * y) ** (-e) / (y - 1j * t * z / xi), 1 - xi)
            W = F(xi) * unit_int(lambda y, z: z * (y * z * V - 1j * t) ** (-e) / (y - 1j * t / xi))
            d = R - W - S0
            out.append((abs(d), abs(R), abs(d * t ** e), 2 * d.real))
        print('     eps %-10s limit %.6f%+.6fi |sum-limit| %s |real alone| %s\n         |sum-limit| |eta^eps| %s%s' % (
            e, complex(S0).real, complex(S0).imag, ' '.join('%.1e' % o[0] for o in out), ' '.join('%.3g' % o[1] for o in out),
            ' '.join('%.4f' % o[2] for o in out),
            '' if isinstance(e, complex) else '   left+right-limit ' + ' '.join('%.1e' % o[3] for o in out)))
    print('   cause: virtual gluon has l^2 = -i eta, cut gluon l^2 = 0; same check with the cut gluon mass term forced to -i eta:')
    for e in (.1, .2):
        out = []
        for t in ETAS:
            S0 = V ** (-e) * (unit_int(lambda y, z: y ** (-1 - e) * z ** (1 - e) * ((F(xi / z) / z if y < 1 - xi else 0) - F(xi)), 1 - xi)
                              - F(xi) * logint(lambda z: z ** (1 - e) * (1 - z) ** (-1 - e), xi))
            G = lambda y, z: (y * z * V - 1j * t) ** (-e) / (y - 1j * t / xi)
            out.append(abs(unit_int(lambda y, z: (F(xi / z) - z * F(xi)) * G(y, z), 1 - xi)
                           - F(xi) * logint(lambda z: z * G(1 - z, z), xi) - S0))
        print('     eps %-5s |sum-limit| %s' % (e, ' '.join('%.1e' % o for o in out)))


def part4():
    print('\n4. DIS cuts with a massless on-shell line at finite eta (scalar integrals)')
    Q2 = 2.
    print('4a. exact virtual vertex, P^2 = 0: int (1-x) (x(1-x)A - i eta)^(-1-eps), A = 1')
    print('4b. exact real interference, struck line 1/(P^2 - i eta): int dt t^-eps/((t - i eta)(t + 1)), closed form')
    print('4c. T_{T} vertex, k-hat^2 = P-hat^2 = 0')
    for e in (-.2, -.1, .1, .2):
        a = [unit_int(lambda x, z: z * (x * z - 1j * t) ** (-1 - e)) for t in ETAS]
        b = [math.pi / cmath.sin(math.pi * e) * ((-1j * t) ** (-e) - 1) / (1 + 1j * t) for t in ETAS]
        c = [unit_int(lambda x, z: z * ((-1j * t) ** (-e) - (x * z * Q2 - 1j * t) ** (-e)) / (e * x * z * Q2)) for t in ETAS]
        a0 = beta(-e, 1 - e)
        c0 = -Q2 ** (-1 - e) * beta(-e, 1 - e) / e
        print('     eps %-5s 4a |I-I0| %s | 4b |I| %s | 4c |I-I0| %s' % (e, *(' '.join('%.2e' % v for v in r) for r in (
            [abs(x - a0) for x in a], [abs(x) for x in b], [abs(x - c0) for x in c]))))


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
