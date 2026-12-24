#!/usr/bin/env python3
"""B62 V9.5: graph-level check of vertexRight, antiVertexLeft, antiVertexRight against vertexLeft.

Run: python3 -B scripts/b62_v95_graph_check.py.  It does not run Lean and proves nothing.  Reference: the transliteration
b99_lean_rules.py (mode "minus", quark-line pass of [GE.7b7]), here on the half-edge labels of UVSkeleton.lean, with the photon
split -a g + b P P, and a random complex blob matrix T(left label, right label), contracted as in [GE.E26], [GE.E10c].
Units: g_s = e_q = 1 and without (2 pi)^(-8), 1/(4 pi), label factor and colour, so c = i pi kappa is pi.
(1) dual/side/pairing map chi: Left -> Right, chains, routing, shell centre, regions, automorphisms (exact, integers);
(2) transport at fixed (l^-, l_T): value(graph, T) = value(vertexLeft, T') (antiquark, Left) or its complex conjugate (Right).
    In the labels of UVSkeleton the UV loop has opposite signs on Left and Right; with equal signs b changes by an arc term;
(3) int dl^- A_0 of the four terms, relative to c times the tree graph of the same side and flow.
Not tested: d != 4, l_reg != 0, other labellings, colour (argued: C_F delta in both directions), eta > 0.
"""
import math, itertools
import numpy as np
import b62_v91_closed_forms as V                              # sets R.G to the quark-first routing
import b99_lean_rules as R
from b99_lean_rules import GM, GP, PAIR, sl, dot

rng = np.random.default_rng(95); q = V.q; I4 = np.eye(4)
cm = lambda: rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
AB = (0.83, -0.41); PP = sl([0.9, 0.35, 0.0, 0.0])
WEIGHT = [(-AB[0] * e, x, y) for x, y, e in PAIR] + [(AB[1], PP, PP)]

VTX = [0, 0, 3, 3, 3, 1, 1, 4, 4, 4, 2, 2]                     # UVSkeleton.lean
PAIRS = {False: [3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7], True: [6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7]}
SIDE = {False: [1, 1, 0, 1, 1], True: [1, 1, 0, 0, 0]}
FIELD = "qQqQgqQqQgqQ"; dual = {'q': 'Q', 'Q': 'q', 'g': 'g'}
KIND = ['T', 'ph', 'ph', 'g', 'g']
CHI = [2, 6, 10, 1, 9, 7, 3, 5, 11, 4, 0, 8]                   # half-edges of vertexLeft -> vertexRight
NAME = {(0, 0): "vertexLeft", (1, 0): "vertexRight", (0, 1): "antiVertexLeft", (1, 1): "antiVertexRight"}

def build(right, anti):
    pr = PAIRS[bool(right)]
    g = R.G(KIND, [(v, dual[f] if anti else f) for v, f in zip(VTX, FIELD)], [(h, pr[h]) for h in range(12) if h < pr[h]],
            [bool(s) for s in SIDE[bool(right)]], {0, 3})
    g.As = [{0}, {0, 3}]; g.anti = anti; return g

def born_graph(anti):
    g = R.G(['T', 'ph', 'ph'], [(v, dual[f] if anti else f) for v, f in zip([0, 0, 1, 1, 2, 2], "qQqQqQ")],
            [(0, 3), (2, 5), (4, 1)], [True, True, False], {0}); g.As = [{0}]; g.anti = anti; return g

def phys(g, right, k, l):
    """(minus, T) momentum out of vtx h: k leaves T on the left; the gluon carries l from the first vertex along k to the second."""
    a = lambda s, x: [s * y for y in x]; P = [k[0] + q[1], *k[1:]]; d = lambda x: [u - v for u, v in zip(x, l)]
    if g.nH == 6: half = {0: k, 2: P, 4: k}
    elif right: half = {0: k, 5: P, 7: d(P), 10: d(k), 2: k, 9: l}
    else: half = {0: k, 2: d(k), 5: d(P), 7: P, 10: k, 4: l}
    return {**half, **{g.pair[h]: a(-1, p) for h, p in half.items()}}

def flow(g):
    h = next(h for h in range(g.nH) if g.field[h] == 'q' and g.vtx[h] == 0); out = [h]
    while g.vtx[g.pair[h]] != 0:
        v = g.vtx[g.pair[h]]; h = next(x for x in range(g.nH) if g.vtx[x] == v and g.field[x] == 'q'); out.append(h)
    return out

def chain(t, L):
    """b99_lean_rules.chain with the photon split and the blob matrix BLOB[start of the flow, end of the flow]."""
    g = t.g; quark = flow(g); tr = 0; A0 = BLOB
    def line(ho):
        if g.atT(ho): return I4
        left = g.side[g.vtx[ho]]
        return sl(t.mom(ho if left else g.pair[ho], L)) if g.cut(ho) else (1j if left else -1j) * sl(t.mom(ho, L))
    gl = [h for h in range(g.nH) if g.field[h] == 'g' and h < g.pair[h]]; opts = [(1, None, None)]
    if gl:
        h = gl[0]; h2 = g.pair[h]; pre = -1j if g.side[g.vtx[h]] else 1j; assert not g.cut(h)
        if h in t.kglu or h2 in t.kglu:
            m = h if h in t.kglu else h2; p = t.mom(m, L); opts = [(pre / p[0], sl(p), GP) if m == h else (pre / p[0], GP, sl(p))]
        else: opts = [(pre * e, x, y) for x, y, e in PAIR]
    lines = {ho: line(ho) for ho in quark}
    for (cg, m1, m2), (w, a, b) in itertools.product(opts, WEIGHT):
        ph = iter((a, b)); mats = []
        for ho in quark:
            mats.append((ho, lines[ho])); v = g.vtx[g.pair[ho]]
            if v != 0: mats.append((None, (1j if g.side[v] else -1j) * (next(ph) if g.kinds[v] == 'ph' else m1 if g.vtx[gl[0]] == v else m2)))
        M = A0; body = mats
        if t.pairs:
            idx = [i for i, x in enumerate(mats) if x[0] is not None and (x[0] in t.pairs or g.pair[x[0]] in t.pairs)]
            X = A0
            for x in mats[:idx[0] + 1]: X = x[1] @ X
            for x in reversed(mats[idx[-1]:]): X = X @ x[1]
            M = GM / 2 * np.trace(GP @ X) / 2; body = mats[idx[0] + 1:idx[-1]]
        for x in body: M = x[1] @ M
        tr = tr + cg * w * np.trace(M)
    return tr

cutF = lambda p: math.pi / p if p > 0 else 0.0
def value(t, l, blob, close=1):
    """b99_lean_rules.value for one cut line; the numerator is fitted at the scale of the poles, needed at large l_T.
    Upper residues only, whatever the i0 sign ([LF.27j]): no arc term.  close = -1: the lower residues, i.e. loop u reversed."""
    g = t.g; t.q = q; h = g.reps[0]; j, = g.solve; a = int(g.lc[h][j]); assert len(g.reps) == 1 and not any(g.lc[h][i] for i in g.free)
    def full(m):
        L = [[m, *x] for x in l]; L[j][0] = 0.0
        p = t.mom(h, L, t.hard is not None); w = cutF(p[1])    # hard cut: projected momentum, plus component of loop j solved
        L[j][0] = ((p[2] ** 2 + p[3] ** 2) / (2 * p[1]) - p[0]) / a; return L, w
    L, w = full(0.0)
    if w == 0: return 0.0
    r = t.mom(blob, L, False); w *= R.phi(r[0], r[1], r[2:])
    if not g.free: return complex(w * chain(t, L))
    D = []
    for e in range(g.nH):
        if e > g.pair[e] or g.atT(e) or g.cut(e): continue
        s = [dot(p, p) for p in (t.mom(e, full(m)[0]) for m in (0.0, 1.0))]; D.append((s[1] - s[0], s[0], 1 if g.side[g.vtx[e]] else -1))
    big = max(abs(a) for a, _, _ in D); assert min(abs(a) for a, _, _ in D) > 1e-10 * big; sc = max(abs(b / a) for a, b, _ in D)
    xs = np.array([0.7, -1.3, 2.1, -2.9]); P = np.polyfit(xs, np.array([chain(t, full(sc * x)[0]) for x in xs], complex), 3)
    up = [i for i, (a, _, s) in enumerate(D) if -s * close / a > 0]
    if len(up) == len(D): return complex(close * w * 2j * math.pi * P[1] / sc ** 2 / math.prod(a for a, _, _ in D))
    tot = 0.0
    for i in up:
        a, b, _ = D[i]; m = -b / a
        tot += close * 2j * math.pi * np.polyval(P, m / sc) / a / math.prod(a2 * m + b2 for n, (a2, b2, _) in enumerate(D) if n != i)
    return complex(tot * w)

def ev(g, right, name, k, l, T, close=1):
    """T[left label, right label]; the flow starts at the left leg for a quark, at the right leg for an antiquark."""
    global BLOB
    BLOB = T.T if g.anti else T; s = -1 if g.anti else 1       # value() reads the outgoing quark leg: -k for an antiquark
    R.phi = lambda p, m, w: (1 + .3 * s * m - .2 * s * w[0]) / (1 + p * p + m * m + w[0] ** 2 + w[1] ** 2)
    p = phys(g, right, k, l); L = []
    for c in g.chords: v = list(p[c]); v[0] -= g.qc[c] * q[1]; L.append(v)
    return value(R.terms(g, name), L, next(h for h in (0, 1) if g.field[h] == 'q'), close)

def intertwiner(f):
    """The matrix S, unique up to scale, with S f(gamma) = gamma S for all gamma."""
    A = np.vstack([np.kron(f(x).T, I4) - np.kron(I4, x) for x in (GM, GP, *R.GT)]).astype(np.complex128)
    d, vh = np.linalg.svd(A)[1:]; assert d[-1] < 1e-12 < 1e-3 < d[-2]; return vh[-1].conj().reshape(4, 4, order='F')
CC = intertwiner(lambda x: -x.T)                               # charge conjugation: CC X^T CC^-1 = (-1)^n (reversed word of length n)
H = intertwiner(lambda x: x.conj().T)                          # H X^dagger H^-1 = reversed word (H = gamma^0 if that is hermitian)
inv = np.linalg.inv
def blob_left(right, anti, T):
    """T' with value(graph, T) = value(vertexLeft, T') (Left), = conj value(vertexLeft, T') (Right).  All words are odd: sign -1 of CC."""
    if right: T = inv(H.conj()) @ T.conj().T @ H.conj() if anti else H.conj().T @ T.conj().T @ inv(H.conj().T)
    return -CC.T @ T @ inv(CC.T) if anti else T

def automorphisms(g):
    n = 0
    for s in itertools.permutations(range(g.nV)):
        if any(g.kinds[s[v]] != g.kinds[v] or g.side[s[v]] != g.side[v] for v in range(g.nV)): continue
        sig = lambda h, m: (m(g.vtx[h]), g.field[h], m(g.vtx[g.pair[h]]))
        n += sorted(sig(h, lambda v: s[v]) for h in range(g.nH)) == sorted(sig(h, lambda v: v) for h in range(g.nH))
    assert len({(g.vtx[h], g.field[h], g.vtx[g.pair[h]]) for h in range(g.nH)}) == g.nH
    return n                                                   # half-edges are fixed by (vertex, field, other vertex)

def part1():
    pl, pr = PAIRS[False], PAIRS[True]; vm = [0, 2, 1, 3, 4]
    print("(1) chi: pairing", all(CHI[pl[h]] == pr[CHI[h]] for h in range(12)), " field", all(FIELD[CHI[h]] == FIELD[h] for h in range(12)),
          " vertex of chi h = image of the other end", all(VTX[CHI[h]] == vm[VTX[pl[h]]] for h in range(12)),
          " sides flipped off T", all(SIDE[True][vm[v]] == 1 - SIDE[False][v] for v in range(1, 5)))
    for right, anti in NAME:
        g = build(right, anti); c, t = (5, 3) if right else (7, 2); u = next(j for j in range(2) if not any(g.tgt(h) and g.lc[h][j] for h in range(12)))
        o = 1 - u; tm = {n: R.terms(g, n) for n in ("0", "C", "0C")}
        print(f"  {NAME[right, anti]:15} flow {flow(g)} chords {g.chords} cut line {g.reps} kappa {int(g.lc[t][o] * g.lc[c][o]):+d} cut line sees u: {bool(g.lc[c][u])}"
              f"  A ends of T0, T1, T0T1: {[tm[n].pairs for n in tm]}  K-gluon at {[sorted(tm[n].kglu) for n in tm]}  automorphisms {automorphisms(g)}")
    # the pulled-back routing of vertexRight is a routing of vertexLeft
    for anti in (0, 1):
        gR, gL = build(1, anti), build(0, anti); lc = [gR.lc[CHI[h]] for h in range(12)]; qc = [gR.qc[CHI[h]] for h in range(12)]
        ok = all((lc[pl[h]] == -lc[h]).all() and qc[pl[h]] == -qc[h] for h in range(12)) and all(
            not sum(lc[h] for h in range(12) if VTX[h] == v).any() and sum(qc[h] for h in range(12) if VTX[h] == v) == {1: 1, 2: -1}.get(v, 0) for v in range(5))
        print(f"  routing of {NAME[1, anti]} pulled back by chi conserves momentum on {NAME[0, anti]}: {ok}")

TERMS = ("G", "0", "C", "0C"); KS = ([V.K.km, *V.K.kT], [-0.4 * q[1], .52, -.37], [2.3, -.41, .66])
def part2():
    for right, anti in NAME:
        T = cm(); Tl = blob_left(right, anti, T); out = {n: [] for n in TERMS}; arc = []; g, g0 = build(right, anti), build(0, 0)
        cj = (lambda z: z.conjugate()) if right else (lambda z: z); size = lambda z: max(abs(z), 1e-3)
        for k, lm in itertools.product(KS, (0.31, -0.2, -3.1, 1.7)):
            dif = []
            for lT in ((0.83, -0.42), (-1.9, 2.3)):
                for n in TERMS:
                    x = complex(ev(g, right, n, k, [lm, *lT], T)); out[n].append(abs(x - cj(complex(ev(g0, 0, n, k, [lm, *lT], Tl)))) / size(x))
                dif.append(complex(ev(g0, 0, "G", k, [lm, *lT], Tl)) - complex(ev(g0, 0, "G", k, [lm, *lT], Tl, -1)))
            arc.append((abs(dif[0] - dif[1]) / size(dif[0]), abs(dif[0])))
        print(f"(2) {NAME[right, anti]:15} = " + ("conj " if right else "") + "vertexLeft with T', worst deviation: " + "  ".join(f"{n} {max(v):.0e}" for n, v in out.items()))
    print(f"    b, upper minus lower residues (loop u with the other sign): size up to {max(b for _, b in arc):.1e}, dependence on l_T {max(a for a, _ in arc):.0e}")

def part3():
    x, w = np.polynomial.legendre.leggauss(4)
    for k in KS:
        cuts = sorted({k[0], 0.0, k[0] + q[1], q[1]})
        for right, anti in NAME:
            T = cm(); g = build(right, anti); gb = born_graph(anti); c = {}
            def F(n, lm, t, m=6):
                r = math.sqrt(t); return sum(ev(g, right, n, k, [lm, r * math.cos(2 * math.pi * (i + .5) / m), r * math.sin(2 * math.pi * (i + .5) / m)], T) for i in range(m)) / m
            A0 = lambda n, lm, t=3e5: (F(n, lm, t) - F(n, lm, 2 * t)) * 2 * t
            for n in TERMS:
                c[n] = sum((b - a) / 2 * sum(wi * A0(n, (a + b) / 2 + (b - a) / 2 * xi) for xi, wi in zip(x, w)) for a, b in zip(cuts, cuts[1:]))
            B = {n: ev(gb, right, n, k, [0, 0, 0], T) for n in ("G", "0")}
            tot = c["G"] - c["0"] - (c["C"] - c["0C"])
            print(f"(3) k^- {k[0]:+.2f} {NAME[right, anti]:15} / (pi tree): b {c['G'] / B['G'] / math.pi:+.4f}  " + "  ".join(
                f"{n2} {c[n] / B['0'] / math.pi:+.4f}" for n, n2 in (("0", "T0b"), ("C", "T1b"), ("0C", "T0T1b"))) + f"  total/(B - T0 B) {tot / (B['G'] - B['0']) / math.pi:+.4f}")

if __name__ == "__main__":
    part1(); part2(); part3()
