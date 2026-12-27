#!/usr/bin/env python3
"""B95: is [R.15a.3.p3] (struck-line class) true at k = 2 with limit 0?

Run: python3 -B scripts/b95_p3_check.py.  It does not run Lean and proves nothing.  Evaluator rules: b99_lean_rules.py (routing, approximation,
struckSE) and b62_v95_graph_check.py (random blob matrix, photon split), here with the residue rules [GE.11g].  Units as in b62_v95: g_s = e_q = 1,
no (2 pi)^(-8), label factor, colour; the vertex uvSub (residue +C_F Born per side) is then +pi x tree, the reference for the sign and the size.
(1) entries [GE.19a] and the residue term [GE.E27s] on random labellings;  (2) int dl^- A_0 of the uvSub terms, p2 control on the same code path;
(3) the eps-dependence of the ctQuark tree, traces in integer dimension d;  (4) the finite rest at xi = 1 for a model target;  (5) xi != 1;  (6) wrong input.
Not tested: colour, label factors and the count of labellings (read off the definitions), dominated convergence, eta > 0.
"""
import math, itertools
import numpy as np
import b62_v91_closed_forms as V
import b62_v95_graph_check as E
import b99_lean_rules as R
from b99_lean_rules import GM, GP, PAIR, sl, dot

rng = np.random.default_rng(953); q = V.q; I4 = np.eye(4); FAIL = []
def check(name, ok):
    print(f"   [{'ok' if ok else 'FAIL'}] {name}"); FAIL.extend([] if ok else [name])

# ---- struck graphs: UVClassify.lean selfEnergyCutLeft; the sides of vertices 0..4 give the cut
VTX = [0, 0, 1, 1, 3, 3, 3, 4, 4, 4, 2, 2]; PR = [3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7]; FIELD = "qQqQqQgqQgqQ"
SIDES = {"VL": [1, 1, 0, 1, 1], "VR": [1, 1, 0, 0, 0], "real": [1, 1, 0, 1, 0]}
def build(cut, anti, pv=None, ph=None):
    pv = pv or list(range(5)); ph = ph or list(range(12)); K, S, H = [None] * 5, [None] * 5, [None] * 12
    for v in range(5): K[pv[v]] = E.KIND[v]; S[pv[v]] = bool(SIDES[cut][v])
    for h in range(12): H[ph[h]] = (pv[VTX[h]], E.dual[FIELD[h]] if anti else FIELD[h])
    g = R.G(K, H, [(ph[h], ph[PR[h]]) for h in range(12) if h < PR[h]], S, {pv[0]}); g.As = [{pv[0]}]; g.anti = anti; g.ph = ph; return g
def phys(g, k, l):
    P = [k[0] + q[1], *k[1:]]; half = {0: k, 2: P, 4: [a - b for a, b in zip(P, l)], 6: l, 7: P, 10: k}
    return {g.ph[a]: v for h, p in half.items() for a, v in ((h, p), (PR[h], [-x for x in p]))}
def uvsubs(g):                                                 # [GE.19a] uvSubsOf
    out = []
    for u in range(g.loops):
        ls = [h for h in range(g.nH) if h < g.pair[h] and g.lc[h][u]]
        if any(g.atT(h) or g.cut(h) for h in ls): continue
        cur = any('ph' in (g.kinds[g.vtx[h]], g.kinds[g.vtx[g.pair[h]]]) for h in ls)
        if len(ls) == 2 and any(g.field[h] in 'qQ' for h in ls) and any(g.field[h] == 'g' for h in ls): out.append((u, 'selfEnergy'))
        elif len(ls) == 3 and cur: out.append((u, 'vertex'))
    return out

def part1():
    print("(1) entries on 60 random labellings per cut and flow (integers)")
    for cut, anti in itertools.product(SIDES, (0, 1)):
        seen = set()
        for n in range(60):
            pv, ph = (list(range(5)), list(range(12))) if n == 0 else (list(map(int, rng.permutation(5))), list(map(int, rng.permutation(12))))
            g = build(cut, anti, pv, ph); us = uvsubs(g)
            res = [R.terms(g, m).struck() is not None for m in ("G", "0")]
            glue = bool(us) and any(g.field[g.chords[u]] == 'g' for u, _ in us); seen.add((tuple(k for _, k in us), glue, *res))
        print(f"   {cut:4} anti={anti}: (entries, chord is the gluon, struckSE of G, of T0 G) = {seen}")
        check(f"{cut} anti={anti}", seen == ({((), False, False, False)} if cut == "real" else {(('selfEnergy',), True, True, True)}))

# ---- evaluator: E.chain and E.value with the residue rules; for t.res = {} they are the ones of p2
def chain(t, L, blob):
    g = t.g; quark = flow(g); tr = 0; res = t.res
    def line(ho):                                              # [GE.E10a]
        if g.atT(ho): return I4
        left = g.side[g.vtx[ho]]; i = 1j if left else -1j; r = res.get(ho)
        if g.cut(ho): return (1 if left else -1) * I4 if r == 'cut' else sl(t.mom(ho if left else g.pair[ho], L))
        return i * I4 if r == 'prop' else i * sl(t.mom(r[1] if r else ho, L))
    gl = [h for h in range(g.nH) if g.field[h] == 'g' and h < g.pair[h]]; opts = [(1, None, None)]
    if gl:
        h = gl[0]; h2 = g.pair[h]; pre = -1j if g.side[g.vtx[h]] else 1j
        if h in t.kglu or h2 in t.kglu:
            m = h if h in t.kglu else h2; p = t.mom(m, L); opts = [(pre / p[0], sl(p), GP) if m == h else (pre / p[0], GP, sl(p))]
        else: opts = [(pre * e, x, y) for x, y, e in PAIR]
    T0 = next(v for v in range(g.nV) if g.kinds[v] == 'T'); lines = {ho: line(ho) for ho in quark}
    for (cg, m1, m2), (w, a, b) in itertools.product(opts, E.WEIGHT):
        ph = iter((a, b)); mats = []
        for ho in quark:
            mats.append((ho, lines[ho])); v = g.vtx[g.pair[ho]]
            if v != T0: mats.append((None, (1j if g.side[v] else -1j) * (next(ph) if g.kinds[v] == 'ph' else m1 if g.vtx[gl[0]] == v else m2)))
        M = blob; body = mats
        if t.pairs:
            idx = [i for i, x in enumerate(mats) if x[0] is not None and (x[0] in t.pairs or g.pair[x[0]] in t.pairs)]; X = blob
            for x in mats[:idx[0] + 1]: X = x[1] @ X
            for x in reversed(mats[idx[-1]:]): X = X @ x[1]
            M = GM / 2 * np.trace(GP @ X) / 2; body = mats[idx[0] + 1:idx[-1]]
        for x in body: M = x[1] @ M
        tr = tr + cg * w * np.trace(M)
    return tr
def flow(g):
    T0 = next(v for v in range(g.nV) if g.kinds[v] == 'T'); h = next(h for h in range(g.nH) if g.field[h] == 'q' and g.vtx[h] == T0); out = [h]
    while g.vtx[g.pair[h]] != T0:
        v = g.vtx[g.pair[h]]; h = next(x for x in range(g.nH) if g.vtx[x] == v and g.field[x] == 'q'); out.append(h)
    return out
def value(t, l, blob):                                         # E.value, close = 1, with the 'prop' lines out of the denominators
    g = t.g; t.q = q; h = g.reps[0]; j, = g.solve; a = int(g.lc[h][j]); assert len(g.reps) == 1 and not any(g.lc[h][i] for i in g.free)
    if not hasattr(t, 'res') or t.res is None: t.res = {}
    def full(m):
        L = [[m, *x] for x in l]; L[j][0] = 0.0; p = t.mom(h, L, t.hard is not None); w = E.cutF(p[1])
        L[j][0] = ((p[2] ** 2 + p[3] ** 2) / (2 * p[1]) - p[0]) / a; return L, w
    L, w = full(0.0)
    if w == 0: return 0.0
    ho = next(x for x in range(g.nH) if g.tgt(x) and g.field[x] == 'q'); r = t.mom(ho, L, False); w *= R.phi(r[0], r[1], r[2:]); D = []
    if not g.free: return complex(w * chain(t, L, blob))
    for e in range(g.nH):
        if e > g.pair[e] or g.atT(e) or g.cut(e) or 'prop' in (t.res.get(e), t.res.get(g.pair[e])): continue
        s = [dot(p, p) for p in (t.mom(e, full(m)[0]) for m in (0.0, 1.0))]; D.append((s[1] - s[0], s[0], 1 if g.side[g.vtx[e]] else -1))
    sc = max(abs(b / a) for a, b, _ in D); xs = np.array([0.7, -1.3, 2.1, -2.9])
    P = np.polyfit(xs, np.array([chain(t, full(sc * x)[0], blob) for x in xs], complex), 3); tot = 0.0
    for i, (a, b, s) in enumerate(D):
        if -s / a > 0:
            m = -b / a; tot += 2j * math.pi * np.polyval(P, m / sc) / a / math.prod(a2 * m + b2 for n, (a2, b2, _) in enumerate(D) if n != i)
    return complex(tot * w)
def ev(g, ph, name, k, l, T, struck, wrong=None):
    s = -1 if g.anti else 1; R.phi = lambda p, m, w: (1 + .3 * s * m - .2 * s * w[0]) / (1 + p * p + m * m + w[0] ** 2 + w[1] ** 2)
    p = ph(g, k, l); L = []
    for c in g.chords: v = list(p[c]); v[0] -= g.qc[c] * q[1]; L.append(v)
    t = R.terms(g, name)
    if struck: t = t.struck()
    if wrong == "cut sign": t.res = {h: r for h, r in t.res.items() if r != 'cut'}
    return value(t, L, T.T if g.anti else T)
def coef(g, ph, n, k, T, struck, lo, hi, t=3e5, m=6, order=4):
    """int_lo^hi dl^- uvLogCoeff of the circle average"""
    x, w = np.polynomial.legendre.leggauss(order)
    def F(lm, t):
        r = math.sqrt(t); return sum(ev(g, ph, n, k, [lm, r * math.cos(2 * math.pi * (i + .5) / m), r * math.sin(2 * math.pi * (i + .5) / m)], T, struck) for i in range(m)) / m
    A0 = lambda lm: (F(lm, t) - F(lm, 2 * t)) * 2 * t
    return (hi - lo) / 2 * sum(wi * A0((lo + hi) / 2 + (hi - lo) / 2 * xi) for xi, wi in zip(x, w))

def part2():
    print("(2) int dl^- A_0 / (pi x tree), random complex blob; factor 1/2 of [R.15a.d1r] included for the struck line")
    g = E.build(0, 0); T = E.cm(); k = E.KS[0]; vp = lambda g, k, l: E.phys(g, 0, k, l); gb = E.born_graph(0); c = {}
    cuts = sorted({k[0], 0.0, k[0] + q[1], q[1]})
    for n in E.TERMS: c[n] = sum(coef(g, vp, n, k, T, False, a, b) for a, b in zip(cuts, cuts[1:]))
    B = [E.ev(gb, 0, n, k, [0, 0, 0], T) for n in ("G", "0")]; r = (c["G"] - c["0"] - c["C"] + c["0C"]) / (B[0] - B[1]) / math.pi
    print(f"   control, p2 vertexLeft: (b - T0 b - T1 b + T0 T1 b)/(B - T0 B) = {r:.5f}"); check("control p2 = +1", abs(r - 1) < 1e-3)
    out = []
    for cut, anti, k in itertools.product(("VL", "VR"), (0, 1), E.KS):
        T = E.cm(); gb = E.born_graph(anti); pv, ph = (list(map(int, rng.permutation(n))) for n in (5, 12))
        for g in (build(cut, anti), build(cut, anti, pv, ph)):
            for n, top in (("G", k[0] + q[1]), ("0", q[1])):
                B = E.ev(gb, 0, n, k, [0, 0, 0], T)
                inside = coef(g, phys, n, k, T, True, 0, top) / B / math.pi / 2
                outside = max(abs(coef(g, phys, n, k, T, True, a, b, order=2) / B) for a, b in ((-2.0, 0), (top, top + 2)))
                out.append((n, inside, outside))
    for n in ("G", "0"):
        v = [a for m, a, _ in out if m == n]; print(f"   {'exact' if n == 'G' else 'T_0':5} per side: mean {np.mean(v):.5f}, spread {max(abs(x + .5) for x in v):.0e} from -1/2; outside 0 < l^- < p^-: {max(o for m, _, o in out if m == n):.0e}  ({len(v)} cases)")
        check(f"uvSub {n} = -1/2 per side", max(abs(x + .5) for x in v) < 1e-3)
        check(f"no support outside, {n}", max(o for m, _, o in out if m == n) < 1e-3)

def ct_word(ps, left, flip):
    """cut line, ctQuark vertex, on-shell line, as in [GE.E10a]; ps = slash of the positive-energy momentum (left to right), c = 1.
    left: insertion left of the cut; flip: the flow crosses from right to left (antiquark flow), so its momentum is -p."""
    i = 1j if left else -1j; return (-1 if flip else 1) * i * i * (-ps if flip else ps)

def traces(D, i, T, Pv, p, qv, Q, ct):
    """photon trace [GE.E7] in integer dimension D, vectors (plus, minus, x, y); ct: the line p with the ctQuark insertion instead of p-slash."""
    g = V.clifford(D); N = len(g[0]); r2 = math.sqrt(2); gp, gm = (g[0] + g[D - 1]) / r2, (g[0] - g[D - 1]) / r2; perp = g[1:D - 1]
    s = lambda v: v[0] * gm + v[1] * gp - sum(x * m for x, m in zip(v[2:], perp)); tr = lambda M: np.trace(M).real * 4 / N
    pair = [(gp, gm, 1), (gm, gp, 1)] + [(m, m, -1) for m in perp]
    X = ct_word(s(p), *ct) if ct else s(p)
    Pq = dot(Pv, qv); Pt = dot(Pv, Pv) + Pq ** 2 / Q ** 2; A = s(T)
    a = -sum(e * tr(A @ m2 @ X @ m1) for m1, m2, e in pair); b = tr(A @ s(Pv) @ X @ s(Pv)) / Pt
    return (a + b) / (D - 2) if i == 1 else Pq * (a + (D - 1) * b) / ((D - 2) * Pt)

def part3():
    print("(3) tree at dimension d = 4, 6, 8, 10: W(d) = W(4) + (1/(d-2) - 1/2) c_i (F2/r - F1)|_4, and ctQuark = -c x Born at every d")
    Pv = [1.0, .5, 0, 0]; Q = 3.0; x = .3; qv = [-x, Q * Q / (2 * x), 0, 0]; r = dot(Pv, qv) / (dot(Pv, Pv) + dot(Pv, qv) ** 2 / Q ** 2); d1 = d2 = 0
    for _ in range(5):
        T = rng.normal(size=4); p = rng.normal(size=4); f = {(i, D): traces(D, i, T, Pv, p, qv, Q, False) for i in (1, 2) for D in (4, 6, 8, 10)}
        for (i, D), v in f.items():
            d1 = max(d1, abs(v - f[i, 4] - (1 / (D - 2) - .5) * (1 if i == 1 else r) * (f[2, 4] / r - f[1, 4])) / abs(v))
            d2 = max(d2, *(abs(traces(D, i, T, Pv, p, qv, Q, ct) + v) / abs(v) for ct in itertools.product((1, 0), (0, 1))))
    print(f"   worst relative deviation {d1:.0e}, {d2:.0e}"); check("eps-form of the tree", d1 < 1e-9 and d2 < 1e-9)

def model(Q, i, x=.3, M2=1.0):
    """subtracted Born W(4) and its slope at eps = 0 for the target T = phi(k) (k-slash + k^+/P^+ P-slash), Gaussian phi, P = (1, M2/2, 0)."""
    qm = Q * Q / (2 * x); Pv = np.array([1, M2 / 2, 0, 0]); qv = np.array([-x, qm, 0, 0]); Pq = dot(Pv, qv); Pt = M2 + Pq ** 2 / Q ** 2; r = Pq / Pt
    y, w = np.polynomial.legendre.leggauss(60); km = 5 * y; kT = 2.5 * (y + 1); tot = np.zeros(4)
    for a, wa in zip(km, 5 * w):
        for t, wt in zip(kT, 2.5 * w):
            for n, sg in ((0, 1), (1, -1)):                    # exact, T_0; T_0: k-hat^+ = x in the hard part, blob at (x, k^-, k_T), gamma^- projection
                pm = a + qm if n == 0 else qm
                if pm <= 0: continue
                kp = x + (t * t / (2 * pm) if n == 0 else 0); k = np.array([kp, a, t, 0]); p = k + qv if n == 0 else np.array([0, qm, 0, 0])
                ph = math.exp(-t * t - a * a - kp * kp) * wa * wt * t * math.pi / pm; T = k + kp * Pv
                if n: T = np.array([T[0], 0, 0, 0])
                a1 = 2 * 4 * dot(T, p); b1 = 4 * (2 * dot(T, Pv) * dot(Pv, p) - dot(Pv, Pv) * dot(T, p)) / Pt       # -g part/(d-2) is (2/(d-2)) (d-2)/2: eps-free
                F1 = (a1 + b1) / 2; F2 = r * (a1 + 3 * b1) / 2; c = 1 if i == 1 else r
                tot += sg * ph * np.array([F1 if i == 1 else F2, c * (F2 / r - F1) / 2, 0, 0]); tot[2] += ph * (F1 if i == 1 else F2) * (n == 0)
    return tot[:3]

g_ = math.gamma
pole = lambda e: math.pi * (4 * math.pi) ** e * g_(1 + e) / e  # poleFactor/eps (its analytic prefactors (mu etc.) as in UVCancelCatEarsResidue)
d2 = lambda e: -(4 * math.pi) ** e / g_(1 - e) / e             # delta_2/C_F at xi = 1
eps_slope = lambda e: 1 / (2 - 2 * e) - .5
def p3(W, S, e, uv=-.5): return 2 * (pole(e) * uv * W / math.pi - .5 * d2(e) * (W + 2 * eps_slope(e) * S))
def p2(W, S, e): return 2 * (pole(e) * W / math.pi + d2(e) * (W + 2 * eps_slope(e) * S))

def part4():
    print("(4) xi = 1, C_F = 1, N = 3!6! divided out: class sums at eps -> 0 against -/+ C_F x slope S; W = Born - T0 Born")
    e = 1e-5; last = {}
    for i in (1, 2):
        for Q in (4., 8., 16., 32., 64.):
            W, S, B = model(Q, i); a, b = p2(W, S, e), p3(W, S, e); ok = abs(a + 2 * S) < 1e-3 * abs(S) and abs(b - S) < 1e-3 * abs(S)
            print(f"   F{i} Q={Q:4.0f}: W/B {W/B: .3e}  S/B {S/B: .4e} (x Q^2: {S/B*Q*Q: .3f})  p2 {a/S:+.4f} S  p3 {b/S:+.4f} S  sum {(a+b)/S:+.4f} S")
            last[i, Q] = S / B
            if not ok: check(f"limits F{i} Q={Q}", False)
        check(f"F{i}: limits p2 = -2 S, p3 = +S, sum = -S != 0", abs(S) > 1e-9 * abs(B)); check(f"F{i}: S/B ~ Q^-2", abs(last[i, 32.] / last[i, 64.] - 4) < .1)

def part5():
    print("(5) xi != 1: on main both values are gated to 0 ([R.15a.d1r], [GE.15r]).  Without the gate:")
    l = rng.normal(size=4); L = sl(l); f = sum(e * a @ L @ b for a, b, e in PAIR); check("l l l = l^2 l and g^mu l g_mu = -2 l", np.allclose(L @ L @ L, dot(l, l) * L) and np.allclose(f, -2 * L))
    for xi in (0., 3.):                                        # -(g - (1 - xi) l l/l^2): numerator 2 l + (1 - xi) l, against 2 l at xi = 1
        uv = (2 + 1 - xi) / 2; print(f"   xi = {xi}: uvSub {-.5*uv:+.2f}, ctQuark {.5*xi:+.2f} (x C_F W/eps per side): pole left {-.5*uv+.5*xi:+.2f}; gated on main: 0")

def part6():
    print("(6) wrong inputs must fail")
    W, S, _ = model(16., 1); a, b = (abs(p3(W, S, e, uv=-1.)) for e in (1e-3, 1e-5)); check("without the 1/2 on the uvSub a pole is left", b > 50 * a)
    k = E.KS[0]; T = E.cm(); g = build("VR", 0); f = lambda w: ev(g, phys, "G", k, [.4, 3., 1.], T, True, w); check("cut line with the bare numerator changes the value", abs(f("cut sign") / f(None) - 1) > 1e-2)

if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5(); part6()
    print("FAILED: " + "; ".join(FAIL) if FAIL else "all checks as expected")
