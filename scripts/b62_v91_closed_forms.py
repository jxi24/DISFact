#!/usr/bin/env python3
"""B62 V9.1: closed forms of [GE.E30b] uvBarPoint for the four terms of [R.15a.3.p2.v89] on vertexLeft, in (l^-, l_T).

Run: python3 -B scripts/b62_v91_closed_forms.py.  It does not run Lean and proves nothing.  Reference: the
transliteration b99_lean_rules.py (mode "minus"), with the quark-line pass [GE.7b7] added to the tree search.
Tested: (1) lsq = 0, d = 4: value after the l^+ residues, absolute normalization, in several labellings;
(2) lsq != 0: the coefficient of lsq in the three denominators ([GE.E21a], [GE.E21c]);
(3) the l_T -> infinity coefficients int dl^- A_0 of the four terms, against the ones recorded in B62.
(4) the d-dimensional numerators (metric and P P photon terms, l_reg^2 = lsq, a general blob matrix), by explicit gamma matrices in
d = 6, 8 with l_reg in the extra directions; (5) the value for eta > 0 against a quadrature on the real line, both signs of i eta;
(6) the antiquark graph and the Right side against the transliteration (one point per term).  Not tested: H.extra = false.
"""
import math, itertools, sys
import numpy as np
import b99_options_check as O
import b99_lean_rules as R
from b99_lean_rules import sl, dot, GM, GP, PAIR, phi

class GQ(R.G):
    """[GE.7b6]: the quark lines first, then all allowed lines."""
    def bfs(s, ok, vis):
        return super().bfs(ok, super().bfs(lambda h: ok(h) and s.field[h] != 'g', vis))
R.G = GQ

K = O.Kin(); q = [float(x) for x in K.q]
sub = lambda a, b: [x - y for x, y in zip(a, b)]
add = lambda a, b: [x + y for x, y in zip(a, b)]

def closed(name, k, l, q, lsq=0.0):
    """(weight, blob momentum, [(a, b)] of the denominators a l^+ + b, numerator(l^+)); k, l = (minus, x, y)."""
    kh = [-q[0], 0.0, 0.0, 0.0]                                # k-hat: (k-hat + q)^2 = 0 at q_T = 0
    if name == "G":
        P = [k[0] + q[1], k[1], k[2]]                          # the cut quark's (minus, T)
        w = math.pi / P[0] if P[0] > 0 else 0.0
        kk = [(P[1] ** 2 + P[2] ** 2) / (2 * P[0]) - q[0], *k]
    else:
        w = math.pi / abs(q[1]) if q[1] > 0 else 0.0; kk = [kh[0], *k]
    K0 = kk if name in ("G", "C") else kh                      # k as seen by the triangle line next to the target
    H0 = kk if name == "G" else kh                             # k as seen by the hard lines
    proj = lambda X: GM / 2 * np.trace(GP @ X) / 2
    def mom(lp):
        L = [lp, *l]; Lh = L if name in ("G", "0") else [lp, 0.0, 0.0, 0.0]
        return L, sub(K0, L), add(sub(H0, Lh), q), add(H0, q)   # gluon, k - l, k - l + q, k + q
    def num(lp):
        L, a, b, c = mom(lp); tot = 0
        gl = [(1.0, x, y, e) for x, y, e in PAIR] if name in ("G", "0") else [(1 / lp, GP, sl(L), 1)]
        for (cg, near, far, e), (m1, m2, e2) in itertools.product(gl, PAIR):      # near: end on the target quark
            A = GM if name in ("G", "C") else proj(GM)          # T_0: pair projection of the blob
            X = sl(a) @ near @ A
            if name == "C": X = proj(X)                         # T_1: pair projection of blob + gluon vertex + line
            if name == "0C": X = proj(sl(a) @ near @ A)
            tot = tot + cg * e * e2 * np.trace(m2 @ sl(c) @ far @ sl(b) @ m1 @ X)
        return -1j * tot
    def den(lp):
        L, a, b, c = mom(lp)
        return [dot(L, L) + lsq, dot(a, a) + lsq, dot(b, b) + (lsq if name in ("G", "0") else 0.0)]
    d0, d1 = den(0.0), den(1.0)
    return w, kk, [(y - x, x) for x, y in zip(d0, d1)], num

def residues(D, num):
    """int dl^+ num / prod(den + i eta), eta -> 0, closing in the upper half plane ([LF.27j]).  In T_1 b and T_0 T_1 b the
    eikonal factor 1/l^+ is cancelled by the numerator (printed as `eikonal`), so num is a polynomial there too."""
    big = max(abs(a) for a, _ in D); S = max(abs(b / a) for a, b in D if abs(a) >= 1e-13 * big)   # fit in l^+ / S
    xs = np.array([0.7, -1.3, 2.1, -2.9]); ys = np.array([num(S * x) for x in xs], complex)
    P = np.polyfit(xs, ys, 3); eik = abs(np.polyfit(xs, ys * xs, 3)[-1]) / max(abs(ys)); tot = 0.0
    live = [i for i, (a, _) in enumerate(D) if abs(a) >= 1e-13 * big]; up = [i for i in live if D[i][0] < 0]
    if len(up) == len(D):                                      # all poles above: the sum is the coefficient of 1/l^+ at
        return 2j * math.pi * P[1] / S ** 2 / math.prod(a for a, _ in D), eik   # infinity (deg num <= 2); no cancellation
    for i in up:
        a, b = D[i]; m = -b / a; r = np.polyval(P, m / S) / a
        for j, (a2, b2) in enumerate(D):
            if j != i: r /= a2 * m + b2
        tot += 2j * math.pi * r
    return tot, eik

def value(name, k, l, q):
    w, kk, D, num = closed(name, k, l, q); r, eik = residues(D, num)
    return complex(r * w * phi(kk[0], kk[1], kk[2:])), eik

def born(name, k, q):
    """B and T_0 B with the same conventions, without vertex signs."""
    w, kk, _, _ = closed(name, k, [.3, .1, .2], q); H = add([-q[0], 0, 0, 0] if name != "G" else kk, q)
    A = GM if name == "G" else GM / 2 * np.trace(GP @ GM) / 2
    return w * phi(kk[0], kk[1], kk[2:]) * sum(e * np.trace(m2 @ sl(H) @ m1 @ A) for m1, m2, e in PAIR).real

def A0(name, k, lm, q, T):
    """uvLogCoeff: F(l_T^2 = t) = F(infinity) + A_0 / t + ..., F the circle average; F(infinity) (uvLead) drops out of the
    difference of two radii."""
    def F(t, n=8):
        r = math.sqrt(t)
        return sum(value(name, k, [lm, r * math.cos(2 * math.pi * (i + .5) / n), r * math.sin(2 * math.pi * (i + .5) / n)], q)[0]
                   for i in range(n)).real / n
    return (F(T) - F(2 * T)) * 2 * T

def clifford(D):
    """gamma^0..gamma^{D-1}, size 2^{D/2}; signature + - ... -."""
    s1, s2, s3 = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]); n = D // 2; out = []
    for i in range(n):
        for s in (s1, s2):
            M = np.eye(1)
            for j in range(n): M = np.kron(M, s3 if j < i else s if j == i else np.eye(2))
            out.append(M)
    return [out[0]] + [1j * m for m in out[1:]]

def check_d(D, rng):
    """(4): numerators as traces normalized to tr 1 = 4; vectors are (plus, minus, x, y, extra ...)."""
    g = clifford(D); r2 = math.sqrt(2); N = len(g[0]); gp, gm = (g[0] + g[D - 1]) / r2, (g[0] - g[D - 1]) / r2; perp = g[1:D - 1]
    s = lambda v: v[0] * gm + v[1] * gp - sum(x * m for x, m in zip(v[2:], perp))
    ip = lambda a, b: a[0] * b[1] + a[1] * b[0] - sum(x * y for x, y in zip(a[2:], b[2:]))
    tr = lambda *M: np.trace(np.linalg.multi_dot(M)) * 4 / N
    pair = [(gp, gm, 1), (gm, gp, 1)] + [(m, m, -1) for m in perp]
    vec = lambda v: np.array([*v, *[0.0] * (D - 4)]); y = 0.77; rho = 1.3
    lT = vec([0, 0, 0, 0]); lT[4] = rho; lsq = -rho ** 2; k = vec([.4, -.3, .5, .2]); Q = vec([-.3, 2.1, 0, 0]); P = vec([.9, .35, 0, 0])
    l4 = vec([y, .6, -.8, .45]); l = l4 + lT; A = s(vec(rng.normal(size=4))); n, nb = gp, gm
    a4, b4, c = k - l4, k - l4 + Q, k + Q; a, b = a4 - lT, b4 - lT; pi = lambda X: gm / 2 * np.trace(gp @ X) / N * 2
    dev = lambda x, z: abs(x - z) / max(abs(x), 1e-3); w = []
    for B in (A, pi(A)):                                       # b, and T_0 b with k arbitrary
        ref = sum(e * f * tr(m2, s(c), r1, s(b), m1, s(a), r2_, B) for m1, m2, e in pair for r1, r2_, f in pair)
        w.append(dev(ref, -2 * (4 * ip(c, a4) * tr(s(b4), B) + (D - 4) * (tr(s(c), s(a4), s(b4), B)))
                     + (4 - D) * (4 * ip(c, b4) * tr(s(a4), B) + (D - 4) * tr(s(c), s(b4), s(a4), B)) + (D - 2) * (4 - D) * lsq * tr(s(c), B)))
        ref = sum(f * tr(s(P), s(c), r1, s(b), s(P), s(a), r2_, B) for r1, r2_, f in pair)
        w.append(dev(ref, -2 * tr(s(P), s(c), s(a4), s(P), s(b4), B) + (4 - D) * tr(s(P), s(c), s(b4), s(P), s(a4), B)
                     + (D - 2) * lsq * tr(s(P), s(c), s(P), B)))
    ch, hh = vec([0, Q[1], 0, 0]), vec([-y, Q[1], 0, 0])       # k-hat + q, h-hat
    X = pi(s(a) @ n @ A); tA = np.trace(gp @ A) * 4 / N        # T_1 b and (k -> k-hat) T_0 T_1 b
    ref = sum(e * tr(m2, s(ch), s(l), s(hh), m1, X) for m1, m2, e in pair) / y
    w.append(dev(ref, (2 - D) * 8 * Q[1] ** 2 * a[0] * tA / 2)); w.append(abs(tr(s(P), s(ch), s(l), s(hh), s(P), X)))
    w.append(abs(X - pi(s(a) @ n @ pi(A))).max())              # T_0 T_1 b: the inner projection of the blob is redundant
    return w

def check_eta(sg, eta=0.3):
    """(5): lim_{delta -> 0} of the damped integral [LF.27a] = principal value at infinity + i pi N_2 / prod a."""
    a, b, N = [1.2, -0.7, 0.9], [0.4, 1.1, -2.0], [0.3, -1.1, 0.8]
    f = lambda y: (N[0] + N[1] * y + N[2] * y * y) / np.prod([a[i] * y + b[i] + 1j * sg * eta for i in range(3)], axis=0)
    x, w = np.polynomial.legendre.leggauss(2000); t = (x + 1) * math.pi / 4; y = np.tan(t)
    I = np.sum(w * math.pi / 4 * (f(y) + f(-y)) / np.cos(t) ** 2) + 1j * math.pi * N[2] / math.prod(a); tot = 0
    for j in range(3):
        if sg * a[j] < 0:
            z = -(b[j] + 1j * sg * eta) / a[j]
            tot += 2j * math.pi * (N[0] + N[1] * z + N[2] * z * z) / a[j] / math.prod(a[i] * z + b[i] + 1j * sg * eta for i in range(3) if i != j)
    return abs(I - tot) / abs(tot)

def graph2(right, anti):
    """vertexLeft / vertexRight, quark / antiquark: the half-edges of b99_lean_rules.graph, with the flow order PgPg on the Right."""
    seq = "PgPg" if right else "gPgP"; A = {4, 3 if right else 0}; hes = []; pairs = []
    for a, b in ((4, 0), (0, 1), (1, 2), (2, 3), (3, 4)): pairs.append((len(hes), len(hes) + 1)); hes += [(a, 'Q' if anti else 'q'), (b, 'q' if anti else 'Q')]
    gv = [i for i, c in enumerate(seq) if c == 'g']; pairs.append((10, 11)); hes += [(gv[0], 'g'), (gv[1], 'g')]
    side = [True, False, False, False, True] if right else [True, True, True, False, True]
    g = R.G(['ph' if c == 'P' else 'g' for c in seq] + ['T'], hes, pairs, side, A); g.names = {h: h for h in range(12)}; g.As = [{4}, A]; return g

def check_graph(right, anti, name, l, q):
    g = graph2(right, anti); t = R.terms(g, name); k = [K.km, *K.kT]; P = [k[0] + q[1], k[1], k[2]]; L = []
    seg = ([k, P, sub(P, l), sub(k, l), k] if right else [k, sub(k, l), sub(P, l), P, k]) + [l]
    for c in g.chords: v = [x * (1 if c % 2 == 0 else -1) for x in seg[c // 2]]; v[0] -= g.qc[c] * q[1]; L.append(v)
    kk = closed(name, k, l, q)[1]; r = phi(-kk[0], -kk[1], [-x for x in kk[2:]]) / phi(kk[0], kk[1], kk[2:]) if anti else 1.0
    c = value(name, k, l, q)[0] * r
    return R.value(t, L, q, None, "minus"), c.conjugate() if right else c

if __name__ == "__main__":
    rng = np.random.default_rng(5)
    for D in (6, 8): print(f"(4) d = {D}: b, b PP, T0b, T0b PP, T1b, T1b PP, T0T1b projection:", " ".join(f"{x:.0e}" for x in check_d(D, rng)))
    print("(5) eta > 0, sign +, -:", " ".join(f"{check_eta(s):.0e}" for s in (1, -1)))
    for right, anti in itertools.product((False, True), repeat=2):
        for name in ("G", "0", "C", "0C"):
            d, c = check_graph(right, anti, name, [0.31, 0.83, -0.42], q)
            print(f"(6) {'Right' if right else 'Left '} {'antiquark' if anti else 'quark    '} {name:3} definition {d:.8g}  closed {c:.8g}")
    if "-x" in sys.argv: sys.exit()
    print("q", q, " k^-", K.km, "k_T", K.kT)
    pts = [(0.31, (0.83, -0.42)), (-0.17, (1.21, 0.36))]
    labels = [None, [3, 1, 2, 0, 4], [0, 3, 2, 1, 4], [2, 3, 0, 1, 4]]
    for vp in labels:
        g = R.graph("vertex", (1, 1, 1, 0), None, vp)
        print("vertex labels", vp, " chords", [g.names[c] for c in g.chords], " (10 = gluon; 0/1, 8/9 = target legs)")
    worst = 0.0
    for name in ("G", "0", "C", "0C"):
        for lm, lT in pts:
            k = [K.km, *K.kT]; l = [lm, *lT]
            c, P = value(name, k, l, q); out = []
            for vp in labels:
                e = R.ev("vertex", "V", name, k, l, q, "minus", None, vp); out.append(e)
                worst = max(worst, abs(e - c) / max(abs(c), 1.0))
            print(f"{name:3} l^- = {lm:5}: closed {c:.10g}  definition {out[0]:.10g}  eikonal {P:.1e}")
    print(f"(1) worst deviation, relative to max(|value|, 1), {worst:.1e}")
    bad = 0
    for name in ("G", "0", "C", "0C"):
        g = R.graph("vertex", (1, 1, 1, 0)); t = R.terms(g, name); t.q = q
        u = next(j for j, c in enumerate(g.chords) if g.names[c] >= 10); z = [[0.0] * 4 for _ in range(2)]
        e = [list(x) for x in z]; e[u][2] = 1.0; inv = {v: h for h, v in g.names.items()}
        cs = [round((t.mom(inv[h], e)[2] - t.mom(inv[h], z)[2]) ** 2, 12) for h in (10, 2, 4)]
        want = [round(b1 - b0, 12) for (_, b0), (_, b1) in zip(closed(name, [K.km, *K.kT], [.3, .1, .2], q)[2],
                                                                closed(name, [K.km, *K.kT], [.3, .1, .2], q, 1.0)[2])]
        bad += cs != want; print(f"(2) {name:3} coefficients of lsq in l^2, (k-l)^2, (k-l+q)^2: definition {cs}, closed {want}")
    print("(2) mismatches:", bad)
    k = [K.km, *K.kT]; x, wt = np.polynomial.legendre.leggauss(24); eps = 1e-4
    cuts = sorted({k[0], 0.0, k[0] + q[1], q[1]})
    def integ(f):
        tot = 0.0
        for a, b in zip(cuts, cuts[1:]): tot += sum(wi * f((a + b) / 2 + (b - a) / 2 * xi) for xi, wi in zip(x, wt)) * (b - a) / 2
        return tot
    B, T0B = born("G", k, q), born("0", k, q)
    for T in (1e5, 1e6):
        c = {n: integ(lambda lm: A0(n, k, lm, q, T)) for n in ("G", "0", "C", "0C")}
        unit = c["G"] / B
        print(f"(3) l_T^2 = {T:.0e}, k^- = {k[0]}: b/B = {unit:.6g} (unit);  T0b {c['0'] / T0B / unit:+.4f}  T1b {c['C'] / T0B / unit:+.4f}"
              f"  T0T1b {c['0C'] / T0B / unit:+.4f}  regions -T0b-T1b+T0T1b {(-c['0'] - c['C'] + c['0C']) / T0B / unit:+.4f}")
        print("    outside the hull:", [f"{A0(n, k, lm, q, T) / unit / B:.1e}" for n in ("G", "0", "C", "0C") for lm in (cuts[0] - .7, cuts[-1] + .9)])
