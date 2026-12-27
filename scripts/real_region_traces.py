#!/usr/bin/env python3
"""[P4.h13.reg.c] Traces of the hard line of T_{T} Gamma for the real-emission graphs, and their normalization.  numpy, about 20 s.
Run: OMP_NUM_THREADS=1 python3 -I scripts/real_region_traces.py          Notes: NOTES/study-p4k2-kernel.md, section 11

The graphs (pairing, sides) are read from HardKernelReal.lean.  From them, not from the table of section 11, the script builds: the quark chain
(openChain), the line momenta (LoopRoute.mom: k^+ only, the full gluon momentum l), the word b4 p3 b3 p2 b2 p1 b1 and its factor
c v4 l3 v3 l2 v2 l1 v1 (chain5_mat, line_prop, line_cut, vertex_current, vertex_qqg), the photon split and gamma^-/2 (preIntegrandD_real).
1. Integer dimension D = 4, 6, 8, 10: explicit gamma matrices, l_T also in the extra directions, all index sums done as sums.
   The traces are polynomials of degree <= 2 in d, so three dimensions fix them; the fourth is a test.
2. Generic d: four-dimensional matrices with the word lemmas (nestMat, crossMat, rungMat, rawMat_*), l_reg^2 = -rho^2.
3. Limit eta -> 0 at (xi, u) against the numerators behind disOneLoop (numerator_*, disOneLoop_plus), pointwise, F1 and F2.
4. Integrated: region evaluator of study_b_region_kernel.py over disOneLoop.plus (Lean closed form, divided by StructFn.weight z) * f0,
   F1 and F2; the ratio is printed as it comes, the overall factor is read off (F1: 1, F2: x).
"""
import math, os, re
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(7)
PI = math.pi
SRC = open(os.path.join(here, '..', 'DISFact', 'Assembly', 'HardKernelReal.lean')).read()
VTX = [0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
QOUT, QIN = {1: 2, 2: 4, 3: 6, 4: 9}, {1: 3, 2: 5, 3: 7, 4: 10}

def graph(name):
    m = re.search(r'abbrev ' + name + r' .*?realG f !\[([\d, ]+)\] \(by decide\) (true|false) (true|false)', SRC, re.S)
    return [int(v) for v in m[1].split(',')], [True, True, False, m[2] == 'true', m[3] == 'true']
GRAPHS = {'rung': 'ladderG', 'struck line': 'struckG', 'interference L': 'outerLeftG', 'interference R': 'outerRightG'}

def chain(p):
    h, out = 0, [0]
    while p[h] != 1:
        h = QOUT[VTX[p[h]]]; out.append(h)
    return out                                                          # [0, h1, h2, h3, h4]

# ---- vectors (plus, minus, perp_1 .. perp_{D-2}), v.w = v+ w- + v- w+ - perp.perp
def dot(a, b): return a[0] * b[1] + a[1] * b[0] - np.dot(a[2:], b[2:])

def momenta(p, side, k, q, l):
    """solve the flow equations [P4.h13.r2] with target leg 0 = k and the cut gluon l leaving the left side"""
    A = np.zeros((0, 12)); B = []
    def eq(d, rhs):
        nonlocal A
        r = np.zeros(12)
        for i, c in d.items(): r[i] += c
        A = np.vstack([A, r]); B.append(rhs)
    z = 0 * k
    for h in range(12): eq({h: 1, p[h]: 1}, z)
    eq({0: 1, 1: 1}, z); eq({2: 1, 3: 1}, q); eq({4: 1, 5: 1}, -q); eq({6: 1, 7: 1, 8: 1}, z); eq({9: 1, 10: 1, 11: 1}, z)
    eq({0: 1}, k); eq({8: 1}, l if side[VTX[8]] else -l)
    X, res, rk, _ = np.linalg.lstsq(A, np.array(B), rcond=None)
    assert rk == 12 and np.abs(A @ X - np.array(B)).max() < 1e-10
    return X

def gammas(D):
    """gamma^mu, mu = 0 .. D-1, signature (+,-,...), size 2^(D/2)"""
    s1, s2, s3 = np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)
    e = []
    n = D // 2
    for a in range(n):
        for s in (s1, s2):
            m = np.eye(1)
            for b in range(n): m = np.kron(m, s3 if b < a else s if b == a else np.eye(2))
            e.append(m)
    g = [e[0]] + [1j * m for m in e[1:]]
    met = [1] + [-1] * (D - 1)
    for i in range(D):
        for j in range(D): assert np.allclose(g[i] @ g[j] + g[j] @ g[i], 2 * (i == j) * met[i] * np.eye(2 ** n))
    return g, met
GAM = {D: gammas(D) for D in (4, 6, 8, 10)}

def slash(v, D):
    g, met = GAM[D]; c = np.zeros(D); c[0], c[D - 1] = (v[0] + v[1]) / 2 ** .5, (v[0] - v[1]) / 2 ** .5; c[1:D - 1] = v[2:]
    return sum(met[i] * c[i] * g[i] for i in range(D))

def word(name):
    """atoms of the hard line, b4 .. b1: ('g',) gluon label, ('A',) photon label, ('p', h) line"""
    p, side = graph(GRAPHS[name]); hs = chain(p)
    b = {h: ('g',) if VTX[h] >= 3 else ('A',) for h in hs[1:]}
    return p, side, hs, [b[hs[4]], ('p', hs[3]), b[hs[3]], ('p', hs[2]), b[hs[2]], ('p', hs[1]), b[hs[1]]]

def factor(p, side, hs, X, sq, eta=0.0):
    """c v4 l3 v3 l2 v2 l1 v1 without the charge; c = -1 from the cut gluon"""
    conj = lambda left, c: c if left else np.conj(c)
    C = -1.0
    for h in hs[1:]:
        C = C * conj(side[VTX[h]], 1j * (4 * PI if VTX[h] >= 3 else 1.0))
    for h in hs[1:4]:
        if side[VTX[h]] != side[VTX[p[h]]]: assert side[VTX[h]] and abs(sq[h]) < 1e-9; continue        # cut line
        C = C * conj(side[VTX[h]], 1j) / (sq[h] + (1j if side[VTX[h]] else -1j) * eta)
    return C

def trace_int(at, X, D, P, pp, mode):
    """tr(p-slash M) in integer dimension by explicit index sums, trace of 1 set to 4"""
    g, met = GAM[D]; N = 2 ** (D // 2); S = {a[1]: slash(X[a[1]], D) for a in at if a[0] == 'p'}
    p = slash(np.concatenate([[pp, 0], np.zeros(D - 2)]), D); Ph = slash(np.concatenate([[P, 0], np.zeros(D - 2)]), D)
    tot = 0
    for m in range(D):
        for r in (range(D) if mode == 'metric' else [None]):
            M = p; w = met[m] * (met[r] if r is not None else 1)
            for a in at: M = M @ (S[a[1]] if a[0] == 'p' else g[m] if a[0] == 'g' else Ph if r is None else g[r])
            tot += w * np.trace(M)
    return tot * 4 / N

def kin(D=4, xi=None, u=None, rho2=None):
    x = rng.uniform(.1, .6); P, qm = rng.uniform(.5, 3, 2); xi = xi or rng.uniform(x, 1); u = u or rng.uniform(.05, .95)
    lp, lm = (1 - u) * (xi - x) * P, qm * u; tt = 2 * lp * lm           # lpOf, gluonMinus, ttOf
    v = rng.normal(size=D - 2); v *= (tt / v.dot(v)) ** .5
    e = lambda a, b, w: np.concatenate([[a, b], w])
    o = np.zeros(D - 2)
    return x, P, qm, xi, u, tt, e(xi * P, 0, o), e(-x * P, qm, o), e(lp, lm, v)

def table(name, d, x, P, qm, xi, u):
    """section 11"""
    eps = (4 - d) / 2; pp = xi * P; ka, al, si, c = 2 * (pp - x * P) * qm, pp * qm * u, pp * qm, 1 / xi
    if name == 'rung': return 16 * (1 - eps) ** 2 * al * ka, 16 * (2 - d) * c ** 2 * (si - al) * al ** 2
    if name == 'struck line': return 16 * (1 - eps) ** 2 * al * ka, 0
    return -16 * (1 - eps) * ((2 * si - ka) * (si - al) + eps * al * ka), 0

def part1():
    worst = {}
    for name in GRAPHS:
        for D in (4, 6, 8, 10):
            for _ in range(3 if D < 10 else 1):
                x, P, qm, xi, u, tt, k, q, l = kin(D); p, side, hs, at = word(name); X = momenta(p, side, k, q, l)
                ka, al = 2 * (xi - x) * P * qm, xi * P * qm * u
                want = {'rung': (-2 * al, -2 * al), 'struck line': (ka, ka)}.get(name, (-2 * al, ka))
                got = [dot(X[h], X[h]) for h in hs[1:4] if side[VTX[h]] == side[VTX[p[h]]]]
                assert np.allclose(sorted(got), sorted(want)), (name, got, want)
                T = table(name, D, x, P, qm, xi, u); scale = 16 * (xi * P * qm) ** 2 * max(1, 1 / xi)
                for j, mode in enumerate(('metric', 'momenta')):
                    v = trace_int(at, X, D, P, xi * P, mode); worst[name, mode] = max(worst.get((name, mode), 0), abs(v - T[j]) / scale)
    for (n, m), v in worst.items(): print(f'   {n:15s} {m:8s} max |trace - table| / scale = {v:.1e}', '' if v < 1e-11 else '   DIFFERS')

def lemma_mat(name, mode, at, X4, lsq, d, P4):
    """sum of the words of chain5_mat by the word lemmas; X4 physical momenta, coefficient of l_reg on a line: X4[h][-1]"""
    s = lambda h: slash(X4[h][:4], 4); hs = [a[1] for a in at if a[0] == 'p']; c = [X4[h][4] for h in hs]
    A, B, C = (s(h) for h in hs); Ps = slash(P4, 4); lab = ''.join('p' if a[0] == 'p' else a[0] for a in at)
    r = lsq
    if mode == 'metric':
        if lab in ('gpApApg', 'ApgpgpA'):                               # rawMat_nested, rawMat_nested_lT
            M = (2 - d) * (2 * C @ A @ B - 2 * B @ A @ C + (2 - d) * A @ B @ C)
            f = r * (2 - d) ** 2
            return M + c[0] * c[1] * f * C + c[1] * c[2] * f * A - c[0] * c[2] * f * B
        f = r * (d - 2) * (4 - d)                                       # rawMat_crossed
        assert abs(c[0] * c[2]) < 1e-12 and np.allclose(cross(d, A, B, C), crossMat(d, A, B, C))
        return crossMat(d, A, B, C) + c[1] * c[2] * f * A + c[0] * c[1] * f * C
    if lab == 'gpApApg':                                                # rawMat_rung
        M = 2 * C @ A @ Ps @ B @ Ps - 2 * Ps @ A @ Ps @ B @ C + 2 * B @ A @ Ps @ Ps @ C - 2 * Ps @ A @ B @ Ps @ C + (2 - d) * A @ Ps @ B @ Ps @ C
        return M - c[0] * c[2] * r * (2 - d) * 2 * dot(P4, X4[hs[1]][:4]) * Ps
    return None

def crossMat(d, c, b, a):
    """crossMat d 0 c b a of UVCrossedFlat.lean"""
    return (8 - 2 * d) * b @ c @ a - 4 * a @ c @ b - (d - 2) * (d - 4) * c @ b @ a + (4 - 2 * d) * c @ a @ b

def cross(d, a, b, c):
    """gamma^m a gamma^n b gamma_m c gamma_n from the contraction identities in d dimensions:
    gamma^n b gamma_m c gamma_n = -2 c gamma_m b + (4-d) b gamma_m c,  gamma^m u v gamma_m = 4 u.v + (d-4) u v"""
    two = lambda u, v: np.trace(u @ v) * np.eye(4) + (d - 4) * u @ v
    return -2 * two(a, c) @ b + (4 - d) * two(a, b) @ c

def part2():
    for name in ('rung', 'struck line', 'interference L', 'interference R'):
        w = [0, 0]
        for d in (3.3, 4.7, 5.21, 2.9):
            x, P, qm, xi, u, tt, k, q, l = kin(4); p, side, hs, at = word(name)
            f = rng.uniform(.2, .8); l4 = l.copy(); l4[2:] *= f ** .5; rho2 = tt * (1 - f)              # l_T^2 = |v|^2 + rho^2
            X4 = momenta(p, side, np.append(k, 0), np.append(q, 0), np.append(l4, 1.0))                 # last entry: ltCoeff
            pv = slash(np.array([xi * P, 0, 0, 0]), 4); P4 = np.array([P, 0, 0, 0]); T = table(name, d, x, P, qm, xi, u)
            M = lemma_mat(name, 'metric', at, X4, -rho2, d, P4)
            w[0] = max(w[0], abs(np.trace(pv @ M) - T[0]) / (16 * (xi * P * qm) ** 2))
            if name == 'rung': w[1] = max(w[1], abs(np.trace(pv @ lemma_mat(name, 'momenta', at, X4, -rho2, d, P4)) - T[1]) / (16 * (P * qm) ** 2))
        print(f'   {name:15s} metric {w[0]:.1e}' + (f'   momenta {w[1]:.1e}' if name == 'rung' else '   momenta: P-slash at an end of the word, trace with P-slash is 0'))

def split(i, d, Pq, Q2):                                                # photonSplit F1, F2 with P^2 = 0
    Pt2 = Pq ** 2 / Q2
    return (1 / (d - 2), 1 / ((d - 2) * Pt2)) if i == 1 else (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2))

def weight(i, z): return 1 if i == 1 else z                             # StructFn.weight

def numer(name, e, z, y, Q2):
    """X, Y of disOneLoop_plus: numerator = realPre (a X + b Y), as in disOneLoop_ladder .. and polyFamily_real"""
    if name == 'rung': return 8 * (e - 1) ** 2 * (1 - z) / y, 4 * (1 - e) * (1 - y) * Q2 / z
    if name == 'struck line': return -8 * (e - 1) ** 2 / (z - 1) * y, 0
    return 8 * (e - 1) * z / (z - 1) / y - 8 * (e - 1) * (e * z - e + z) / (z - 1), 0

def part3():
    """RealForm.h at eta = 0 against realPre * (a X + b Y) / P^+ (labelling factor and charge removed on both sides); the kernel of
    disOneLoop has a further 1 / weight(z), the convolution d xi / xi = dz / z, and the region term an x / z^2 dz: ratio printed for
    region x / z^2 over disOneLoop / z, not normalized"""
    for i in (1, 2):
        for name in GRAPHS:
            r = []
            for D in (4, 6, 8):
                for _ in range(3):
                    x, P, qm, xi, u, tt, k, q, l = kin(D); p, side, hs, at = word(name); X = momenta(p, side, k, q, l)
                    C = factor(p, side, hs, X, {h: dot(X[h], X[h]) for h in hs}); Q2 = 2 * x * P * qm; a, b = split(i, D, P * qm, Q2)
                    tr = [C * trace_int(at, X, D, P, 1.0, m) for m in ('metric', 'momenta')]            # gamma(cvec <1,0,0>)
                    h = 1 / (4 * PI) * (-a * tr[0] + b * tr[1]) / 2 * 4 / 3
                    z = x / xi; e = (4 - D) / 2; ap, bp = split(i, D, Q2 / (2 * z), Q2); A, B = numer(name, e, z, u, Q2)
                    ref = 2 / 3 * 4 * PI * (ap * A + bp * B) / P
                    r.append((h * x / z ** 2 / (ref / weight(i, z) / z), x, z))
            print(f'   F{i} {name:15s} (x / z^2 h0) / (plus / z) = {r[0][0].real:.12f} at x = {r[0][1]:.6f}, z = {r[0][2]:.6f};'
                  f'   max |ratio / weight(x) - 1| = {max(abs(v[0] / weight(i, v[1]) - 1) for v in r):.1e}')

def part4():
    E = {'__file__': os.path.join(here, 'study_b_region_kernel.py'), '__name__': 'study_b'}
    exec(compile(open(E['__file__']).read(), 'study_b', 'exec'), E)
    x, Q, G = E['x'], E['Q'], math.gamma
    def plus(i, name, e, z):
        """Lean closed form without labelling, charge, C_F (mu = 1): realNorm * yInt / weight z"""
        ap, bp = split(i, 4 - 2 * e, Q * Q / (2 * z), Q * Q)
        f = lambda y: np.array([ap * n + bp * m for n, m in [numer(name, e, z, y, Q * Q)]])[0]
        y = np.array([.2, .5, .8]); c = np.linalg.solve(np.array([1 / y, 1 + 0 * y, y]).T, np.array([f(v) for v in y]))
        sh = Q * Q * (1 - z) / z
        I = PI ** (1 - e) / G(1 - e) * sh ** -e * (c[0] * G(-e) * G(1 - e) / G(1 - 2 * e) + c[1] * G(1 - e) ** 2 / G(2 - 2 * e) + c[2] * G(2 - e) * G(1 - e) / G(3 - 2 * e))
        return (2 * PI) ** (-4 + 2 * e) * 2 * PI ** 2 * (4 * PI) / 2 * I / weight(i, z)                 # realPre / C_F
    for e in (-0.3, -0.45):
        for i in (1, 2):
            for name, part, k in (('rung', 'a', 1), ('interference L', 'b', 2), ('struck line', 'c', 1)):
                n = 60; pw = 1 / (-e); a, wa = E['gl'](0, 1, n); z = 1 - (1 - x) * a ** pw; w = wa * (1 - x) * pw * a ** (pw - 1)
                K = k * (w * np.array([plus(i, name, e, v) for v in z]) * E['f0'](x / z) / z).sum()
                print(f'   eps={e} F{i} {name:15s} region / (disOneLoop.plus * f0) = ' + ' '.join(f"{E['region_real'](part, i, e, m) / K:.8f}" for m in (24, 40)) + f'   (x = {x})', flush=True)

if __name__ == '__main__':
    for n in GRAPHS: print(f'   {n:15s} chain {word(n)[2]} word', ' '.join(a[0] + (str(a[1]) if len(a) > 1 else '') for a in word(n)[3]))
    print('1. Explicit gamma matrices, D = 4, 6, 8, 10, l_T in all D - 2 directions'); part1()
    print('2. Word lemmas at d = 3.3, 4.7, 5.21, 2.9 with l_reg^2 = -rho^2'); part2()
    print('3. Limit eta -> 0 against the numerators of disOneLoop, D = 4, 6, 8'); part3()
    print('4. Integrated, against the closed form of disOneLoop'); part4()
