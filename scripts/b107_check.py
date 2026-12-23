#!/usr/bin/env python3
"""B107: region term T_{T} of the graph with one target gluon per side and three cut quark lines.
Run: python3 -B scripts/b107_check.py [labellings].  Paper-side check on the transliteration b99_lean_rules.py; no Lean is run.
Quark flow T -> cur2(R) -b-> qqg1(L) -c-> qqg2(R) -a-> cur1(L) -> T, gluons T-qqg1, T-qqg2; a, b, c are all cut.  Loops 3, cut lines 3, so
no free minus component: the 4-d value ([GE.E15m5-6], mode "minus") and the dim-reg tree value ([GE.E14a], [GE.E14m], mode "plus") are pointwise.
1. T_{T} pointwise in random labellings, by hard cut line; substituted cut momenta after hardMap.
2. The Ward numerator b(b+c)c with the substituted momenta.
3. The integral over all loop momenta for a positive smooth blob, per class of labelling, and its fall-off in Q.
4. Classification: graphs of the same content, PDF partners, and all region terms with a piece of H without a photon on one side."""
import math, random, sys
from collections import Counter, defaultdict
import numpy as np
import b99_lean_rules as R
import p4_k2_classify as M
from b99_options_check import GP, GM, PAIR
R.G.quark_first = True; R.Term.q = (0.0,) * 4
KIND = ['T', 'ph', 'ph', 'g', 'g']                             # 0 T, 1 cur1 L, 2 cur2 R, 3 qqg1 L, 4 qqg2 R
SIDE = [True, True, False, True, False]
LINES = [(0, 'q', 2, 'Q'), (2, 'q', 3, 'Q'), (3, 'q', 4, 'Q'), (4, 'q', 1, 'Q'), (1, 'q', 0, 'Q'), (0, 'g', 3, 'g'), (0, 'g', 4, 'g')]
NAME = {1: 'b', 2: 'c', 3: 'a'}                                # line index -> cut line

def graph(rng, conj=False):
    """conj: charge conjugate (all quark arrows reversed)."""
    vp, hp = list(range(5)), list(range(14))
    if rng: rng.shuffle(vp); rng.shuffle(hp)
    f = lambda x: {'q': 'Q', 'Q': 'q', 'g': 'g'}[x] if conj else x
    hes = []
    for v, x, w, y in LINES: hes += [(v, f(x)), (w, f(y))]
    H = [None] * 14; K = [None] * 5; S = [None] * 5
    for i, (v, x) in enumerate(hes): H[hp[i]] = (vp[v], x)
    for v in range(5): K[vp[v]] = KIND[v]; S[vp[v]] = SIDE[v]
    g = R.G(K, H, [(hp[2 * i], hp[2 * i + 1]) for i in range(7)], S, {vp[0]})
    g.names = {hp[i]: i for i in range(14)}; g.half = {i: hp[i] for i in range(14)}
    return g

def hardline(g, t):
    k = t.hard; dep = [h for h in g.reps if t.mom(h, unit(g, k))[0] != t.mom(h, zero(g))[0]]
    if len(dep) != 1 or any(g.lc[h][k] for h in g.reps if h != dep[0]): return 'none'
    return NAME[g.names[dep[0]] // 2]
zero = lambda g: [[0, 0, 0, 0] for _ in range(g.loops)]
def unit(g, k): L = zero(g); L[k][0] = 1; return L

def legs(g, L, t):
    """Exact momenta out of the target: quark-flow leg to cur2, gluon 1, gluon 2, leg to cur1."""
    return [t.mom(g.half[i], L, False) for i in (0, 10, 12, 9)]
W = [1.0]                                                      # blob width
LAST = {}
def blob(ks): return math.exp(-sum(x * x for k in ks for x in k) / (2 * W[0] ** 2))
def chain(t, L):
    """Trace of [GE.E24] with target gluon entries [GE.E24m]: K-marked -> slash(k^)/(n.k^) at the hard end; unmarked -> slot n (gamma^+)."""
    g = t.g; hat = bool(t.kglu); col = lambda k: [k[0], 0, 0, 0] if hat else k
    p = {}
    for i in (1, 2, 3):
        h = g.half[2 * i]; h = h if g.side[g.vtx[h]] else g.pair[h]; p[NAME[i]] = t.mom(h, L)
    ks = legs(g, L, t); LAST.update(p=p, k=ks)
    v = lambda k: R.sl(col(k)) / k[0] if hat else GP
    left, right = 1j, -1j
    seq = [None, ('ph', right), ('l', 'b'), ('g', left, v(ks[1])), ('l', 'c'), ('g', right, v(ks[2])), ('l', 'a'), ('ph', left)]
    if g.field[g.half[0]] == 'Q': seq = [None] + seq[:0:-1]    # charge conjugate: the flow runs the other way
    tr = 0
    for x, y, e in PAIR:
        ph = iter((x, y)); X = GM
        for s in seq[1:]:
            X = (R.sl(p[s[1]]) if s[0] == 'l' else s[1] * (next(ph) if s[0] == 'ph' else s[2])) @ X
        tr += e * np.trace(X)
    return tr * blob(ks)                                       # target legs carry no propagator (Q-G4)
R.chain = chain; R.phi = lambda *a: 1.0

def coords(g, t, lines, mode, q):
    """Loop coordinates from the exact cut momenta a, b, c flowing left to right (coordinate, x, y)."""
    h = {NAME[i]: next(x for x in (g.half[2 * i], g.half[2 * i + 1]) if g.side[g.vtx[x]]) for i in (1, 2, 3)}
    A = np.array([[g.lc[h[n]][j] for j in range(3)] for n in 'abc'], float)
    rhs = np.array([[lines[n][0] - g.qc[h[n]] * q[0 if mode == 'plus' else 1], *lines[n][1:]] for n in 'abc'])
    return np.linalg.solve(A, rhs).tolist()

def q_of(Q2, xb=0.3): return (-xb, Q2 / (2 * xb), 0.0, 0.0)

def part1(n):
    print('1. pointwise, blob width 6, Q^2 = 3; "graph": unapproximated'); W[0] = 6.0; q = q_of(3.0)
    rng, pr = random.Random(1), random.Random(2)
    pts = [{x: [pr.uniform(.3, 4), pr.uniform(-1, 1), pr.uniform(-1, 1)] for x in 'abc'} for _ in range(5)]
    for conj in (False, True):
        cls = Counter(); ok = Counter(); val = defaultdict(lambda: defaultdict(list)); info = {}
        for i in range(n):
            g = graph(rng if i else None, conj); G = R.Term(g); T0 = G.approx(g.A)
            c = hardline(g, T0); cls[c] += 1
            if len(g.solve) < len(g.reps): cls['no solve loops'] += 1; continue               # greedy [GE.E14g] failed: every value was 0 (B106); does not occur with the rule of B106 (A)
            ok[c] += 1
            for mode in ('minus', 'plus'):
                for j, x in enumerate(pts):
                    L = coords(g, G, x, mode, q)
                    val['graph', mode][j].append(R.value(G, L, q, None, mode))
                    val[c, mode][j].append(R.value(T0, L, q, None, mode))
                    if j == 0 and mode == 'minus' and c in 'abc': info[c] = dict(LAST['p'])
        print('  charge conjugate' if conj else '  graph', 'hard cut line:', dict(cls), 'evaluated:', dict(ok))
        for key in sorted(val, key=str):
            print('    %-6s %-6s' % key, ' | '.join('%.4e%s' % (np.mean(v).real, '' if np.ptp(np.real(v)) < 1e-9 * abs(np.mean(v)) + 1e-300 else ' SPREAD') for v in val[key].values()))
        for c, p in sorted(info.items()):
            print('    substituted cut momenta, hard line %s:' % c, {k: '(+%.3g, -%.3g, T %.0e), p^2 %.3g' % (x[0], x[1], abs(x[2]) + abs(x[3]), 2 * x[0] * x[1] - x[2] ** 2 - x[3] ** 2) for k, x in p.items()})

def part2():
    print('2. b(b+c)c - (b^2 c + c^2 b), and its size when only one of the two lines is on shell, substituted momenta (q^- = 5)')
    for bp, cp, nm in ((0., 1.3, 'b on shell'), (.7, 0., 'c on shell'), (0., 0., 'both')):
        b, c = R.sl([bp, 5, 0, 0]), R.sl([cp, -5, 0, 0]); X = b @ (b + c) @ c
        print('   %-11s identity error %.0e, |b(b+c)c| = %.3g, divided by k^+ = b^+ + c^+: %s' % (
            nm, abs(X - (2 * bp * 5 * c - 2 * cp * 5 * b)).max(), abs(X).max(), '0/0' if bp + cp == 0 else '%.3g' % (abs(X).max() / (bp + cp))))

def part3():
    print('3. integral of T_{T} (mode minus, blob width 1), importance-sampled, 40000 points')
    rng = random.Random(7); W[0] = 1.0; rep = {}
    while len(rep) < 4:
        g = graph(rng); T0 = R.Term(g).approx(g.A)
        if len(g.solve) == 3: rep.setdefault(hardline(g, T0), (g, T0))
    for Q2 in (0.3, 0.9, 1.8, 3.0):
        q = q_of(Q2); out = []
        for c in ('a', 'b', 'c', 'none'):
            g, T0 = rep[c]; pr = random.Random(3); s = s2 = 0; n = 40000 if c in 'ab' else 2000; signs = set()
            for _ in range(n):
                x = {}; w = 1.0
                for nm in 'abc':
                    if nm == c: m = pr.gauss(q[1], 1.5); w *= 1.5 * math.sqrt(2 * math.pi) * math.exp((m - q[1]) ** 2 / 4.5)
                    else: u = pr.uniform(math.log(1e-3), math.log(12)); m = math.exp(u); w *= m * math.log(12e3)
                    t = [pr.gauss(0, 1) for _ in range(2)]; w *= 2 * math.pi * math.exp((t[0] ** 2 + t[1] ** 2) / 2); x[nm] = [m, *t]
                v = R.value(T0, coords(g, T0, x, 'minus', q), q, None, 'minus'); v = v.real * w; s += v; s2 += v * v
                if v: signs.add(v > 0)
            out.append('%s: %.3e +- %.0e%s' % (c, s / n, math.sqrt(max(s2 / n - (s / n) ** 2, 0) / n), ' one sign' if len(signs) == 1 else ''))
        print('   q^- = %.2f  ' % q[1], ' ; '.join(out), flush=True)

def lonely(g, A):
    """A piece of the hard part on one side of the cut (joined by uncut lines) without a photon vertex."""
    H = [v for v in range(g.n) if v not in A]
    for v in H:
        c = g.reach(v, lambda e: not g.cut(e), lambda u: u in H)
        if not any(g.kinds[u] in M.PHOTON for u in c): return True
    return False

def part4():
    M.FULL_BLOB = True; M.RG5B = False; print('4. classification, kept k = 2 graphs')
    dis = [g for g in M.enumerate_graphs(2, True).values() if not M.leg_correction(g)]
    pdf = defaultdict(list)
    for op in ('q0', 'Q0', 'g'):
        for g in M.enumerate_graphs(2, False, op).values():
            if not M.leg_correction(g): pdf[M.content(g, frozenset(v for v in range(g.n) if g.kinds[v] not in (M.OP, M.EIK)))].append((op, g))
    by = defaultdict(list)
    for g in dis:
        for A in M.regions(g): by[M.content(g, A)].append((g, A))
    n = 0
    for c, l in by.items():
        for g, A in l:
            if not lonely(g, A): continue
            n += 1; b105 = M.dis_chain(g) and not M.wall_zero(g)
            print('   photonless piece: %s A=%s chain %s %s' % (M.show(g)[0], sorted(A), M.dis_chain(g), M.wall_zero(g) or 'nonzero'))
            if b105:
                for h, B in l: print('        same content: %s A=%s photonless %s' % (M.show(h)[0], sorted(B), lonely(h, B)))
                for op, h in pdf.get(c, []): print('        PDF partner (%s, %s): %s' % (op, M.pdf_chain(h, op), M.show(h)[0]))
    print('   region terms %d, with a photonless piece of H on one side: %d' % (sum(map(len, by.values())), n))

if __name__ == '__main__':
    part1(int(sys.argv[1]) if len(sys.argv) > 1 else 200); part2(); part4(); part3()
