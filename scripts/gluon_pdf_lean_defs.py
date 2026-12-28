#!/usr/bin/env python3
"""Work package N0 of #288: the planned Lean definitions of the gluon operator, transcribed literally (NOTES/design-gluon-pdf.md section 8).

One Python function per planned (or existing) Lean definition, same names, same term lists. Nothing is imported from gluon_pdf_lib.py.
`d`, momenta and denominators may be numbers or sympy expressions. Checks: gluon_pdf_check_d.py.

Data of [GE.E21] HardSplit: a line momentum is (plus, minus, x, y, c), physical part and coefficient `c` of the regulated l_T [GE.E21a].
`lsq` = l_T^2 <= 0. extra=True: r = 2, l_T in the -2 eps extra dimensions; extra=False: r = 0, l_T in all d - 2 transverse dimensions.
Term lists: an end is LABEL or a flat line [(coefficient, atom), ...] with atom LT or a 4-vector (GEnd.lin of single atoms)."""
import itertools
import numpy as np

LABEL, LT = 'label', 'lT'
PI = np.pi                                                     # replaced by sympy.pi in the symbolic check
rt = 2 ** -.5
gs = lambda: 4 * PI
N, NB = (0, 1, 0, 0), (1, 0, 0, 0)                             # wilsonDir n = (0,1,0_T), n-bar = (1,0,0_T)
BASIS = [(rt, rt, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (rt, -rt, 0, 0)]      # basisSlot mu, components (plus, minus, x, y)
dot = lambda a, b: a[0] * b[1] + a[1] * b[0] - a[2] * b[2] - a[3] * b[3]   # LC.dot
neg = lambda p: tuple(-x for x in p)
vec = lambda v: [(1, v)]


class OutOfScope(Exception): pass


class Term:
    """kind[v], side[v] (True = left); vtx[h], field[h], pair[h]; mom[h] = propMom h = vertexMom h (base term), out of vtx h; K = xi P+."""
    def __init__(s, kind, side, vtx, field, pair, mom, K, lsq=0, extra=True, eta=0., den=True):
        s.kind, s.side, s.vtx, s.field, s.pair, s.mom = kind, side, vtx, field, pair, mom
        s.K, s.lsq, s.extra, s.eta, s.den, s.nH = K, lsq, extra, eta, den, len(vtx)
    def hList(s, v): return [h for h in range(s.nH) if s.vtx[h] == v]
    def find(s, v, f, n=0): return [h for h in s.hList(v) if s.field[h] == f][n]
    def isCut(s, h): return s.side[s.vtx[h]] != s.side[s.vtx[s.pair[h]]]
    def verts(s, k): return [v for v in range(len(s.kind)) if s.kind[v] == k]


sideConj = lambda left, c: c if left else np.conj(c) if isinstance(c, (int, float, complex)) else c.conjugate()
def sqD(t, h): return dot(t.mom[h], t.mom[h]) + t.mom[h][4] ** 2 * t.lsq                                        # [GE.E21c]
def feynmanDenom(t, left, p2): return p2 + (1j if left else -1j) * t.eta if t.eta else p2
def momLine(p): return [(1, tuple(p[:4])), (p[4], LT)]                                                         # [GE.E21b]


# ---------------------------------------------------------------- lines
def gluonTermsD(t, h, I=1j):
    """[GE.E23a], base term, Feynman gauge (the term with 1 - xi is left out): ends at h and at pair h."""
    left = t.side[t.vtx[h]]
    if t.isCut(h): return [(-1, LABEL, LABEL)]
    return [((-I if left else I) / (feynmanDenom(t, left, sqD(t, h)) if t.den else 1), LABEL, LABEL)]      # den=False: test option


def gluonOpTerms(t, hL, hR):
    """The operator pair as one line between its gluon half-edges hL (left operator) and hR (right operator).
    q = momentum absorbed by the vertex on its own side: q = -propMom hL, q' = +propMom hR (mirror amplitude).
    sum_j (K A^j - q^j A^+)(K B^j - q'^j B^+) / K, factors (-i)(+i) = 1."""
    K, q, qp = t.K, neg(t.mom[hL]), t.mom[hR]
    qT = [(1, (0, 0, q[2], q[3])), (q[4], LT)]                 # transverse 4-vector INCLUDING the regulated part
    qpT = [(1, (0, 0, qp[2], qp[3])), (qp[4], LT)]
    qq = q[2] * qp[2] + q[3] * qp[3] - q[4] * qp[4] * t.lsq    # Euclidean q_T . q'_T in d - 2 dimensions
    out = [(-K, LABEL, LABEL), (K, vec(N), vec(NB)), (K, vec(NB), vec(N)), (1, qpT, vec(N)), (1, vec(N), qT), (qq / K, vec(N), vec(N))]
    if not t.extra:                                            # r = 0: the cross terms phys * l_T of qq are needed too
        out += [(1 / K, vec(N), vec(N), [(-1, ([(1, (0, 0, q[2], q[3]))], [(qp[4], LT)])), (-1, ([(q[4], LT)], [(1, (0, 0, qp[2], qp[3]))]))])]
    return out


# ---------------------------------------------------------------- vertices
def gggTermsD(t, v, slots=(0, 1, 2), sided=True):
    """GC_10 * VVV1 [GE.E24g2] as three terms (coefficient, joined pair of half-edges, remaining half-edge, its linear end).
    p = vertexMom, out of the vertex. sided: factor -1 right of the cut (B148); sided=False is the present bosonRule / gggLorentzD."""
    hs = t.hList(v); h = [hs[i] for i in slots]; p = [t.mom[x] for x in h]
    c = -gs() * (1 if t.side[v] or not sided else -1)
    lin = lambda a, b: momLine(tuple(x - y for x, y in zip(p[a], p[b])))
    return [(c, (h[0], h[1]), h[2], lin(0, 1)), (c, (h[0], h[2]), h[1], lin(2, 0)), (c, (h[1], h[2]), h[0], lin(1, 2))]


def eikVertexCoef(t, v, I=1j): return (I if t.side[v] else -I) * gs()                                          # [GE.E32b], the end is n


def wilsonPath(t, op):
    """[G.21b] emissions from the operator to the cut (gluon half-edges at the eikonal vertices)."""
    h, out = t.find(op, 'e'), []
    while not t.isCut(h):
        v = t.vtx[t.pair[h]]; out.append(t.find(v, 'g')); h = [x for x in t.hList(v) if t.field[x] == 'e' and x != t.pair[h]][0]
    return out


def eikLinesD(t, I=1j):
    """[GE.E32d]: +-i/(p+ +- i eta), p+ = sum over the emissions between the segment and the cut."""
    r = 1
    for op in t.verts('op'):
        hs = wilsonPath(t, op); L = t.side[op]
        for j in range(len(hs)):
            pp = sum((t.mom[g] if L else t.mom[t.pair[g]])[0] for g in hs[j:])
            r = r * (I if L else -I) / (pp + (1j if L else -1j) * t.eta if t.eta else pp)
    return r


# ---------------------------------------------------------------- colour
def su3():
    f = np.zeros((8, 8, 8))
    for (a, b, c), x in {(1, 2, 3): 1, (1, 4, 7): .5, (1, 5, 6): -.5, (2, 4, 6): .5, (2, 5, 7): .5, (3, 4, 5): .5, (3, 6, 7): -.5,
                         (4, 5, 8): 3 ** .5 / 2, (6, 7, 8): 3 ** .5 / 2}.items():
        for s, (i, j, k) in ((1, (a, b, c)), (1, (b, c, a)), (1, (c, a, b)), (-1, (b, a, c)), (-1, (a, c, b)), (-1, (c, b, a))): f[i - 1, j - 1, k - 1] = s * x
    T = np.zeros((8, 3, 3), complex)
    for a, (i, j, x) in {0: (0, 1, 1), 1: (0, 1, -1j), 3: (0, 2, 1), 4: (0, 2, -1j), 5: (1, 2, 1), 6: (1, 2, -1j)}.items(): T[a, i, j], T[a, j, i] = x / 2, np.conj(x) / 2
    T[2] = np.diag([.5, -.5, 0]); T[7] = np.diag([1, 1, -2]) / 12 ** .5
    return f, T
F3, T3 = su3()
adjointGenerator = -1j * F3                                    # (T^a)_{bc} = -i f^{abc}


def gluonColorD(t, tgt, slots={}):
    """Colour tensor in the target's half-edges `tgt`: f^{abc} (index order), T^a, delta on lines, and wilsonColor for the operator pair.
    Operator and eikonal vertices do NOT go through colorFactorD: their Wilson line is adjoint there only as Fin 3."""
    ops, ix = [], {h: h for h in range(t.nH)}
    new = itertools.count(t.nH)
    for v, k in enumerate(t.kind):
        if k == 'ggg': ops += [F3, [ix[t.hList(v)[i]] for i in slots.get(v, (0, 1, 2))]]       # the slots of gggTermsD
        if k == 'qqg':
            a, o, i = (next(h for h in t.hList(v) if t.field[h][0] == f) for f in 'gqQ')
            ops += [T3, [ix[a], ix[o], ix[i]]]
    for h in range(t.nH):
        if h < t.pair[h] and t.field[h] != 'e': ops += [np.eye(8 if t.field[h] == 'g' else 3), [ix[h], ix[t.pair[h]]]]
    # wilsonColor: sum_c (T^{g_m} ... T^{g_1})_{c a_L} * conj (same on the right)_{c a_R}
    cut = next(new)
    for op in t.verts('op'):
        cur, hs = ix[t.find(op, 'g')], wilsonPath(t, op); T = adjointGenerator if t.side[op] else adjointGenerator.conj()
        for g in hs: n = next(new); ops += [T, [ix[g], n, cur]]; cur = n
        ops += [np.eye(8), [cut, cur]]
    return np.einsum(*ops, list(tgt), optimize='greedy')


# ---------------------------------------------------------------- lorentzNetD
def follow(vc, lc):
    """vc, lc: half-edge -> ('lab', partner) | ('lin', line) | ('slot', h) on the vertex side and the line side.
    Returns (number of closed cycles, list of (end, end) of the open paths)."""
    seen, paths, cyc = set(), [], 0
    for start_side in (0, 1):
        for h in vc:
            if (h, start_side) in seen or (vc, lc)[start_side][h][0] == 'lab': continue
            a, side, x = (vc, lc)[start_side][h], start_side, h
            while True:
                seen.add((x, 0)); seen.add((x, 1)); side = 1 - side; c = (vc, lc)[side][x]
                if c[0] != 'lab': paths.append((a, c)); break
                x = c[1]
    rest = {h for h in vc if (h, 0) not in seen}
    while rest:
        h0 = x = min(rest); cyc += 1
        while True:
            y = vc[x][1]; rest -= {x, y}; x = lc[y][1]
            if x == h0: break
    return cyc, paths


def scalar(t, u, w):
    """product of two linear ends: (number, transverse vector contracted once with l_T). Atoms: vec.vec, l_T.l_T = lsq, vec.l_T."""
    a, v = 0, [0, 0]
    for c, x in u:
        for e, y in w:
            if x is LT and y is LT: a = a + c * e * t.lsq
            elif x is LT or y is LT:
                if not t.extra: z = y if x is LT else x; v = [v[0] + c * e * z[2], v[1] + c * e * z[3]]
            else: a = a + c * e * dot(x, y)
    return a, v


def pairings(l):
    if not l: yield []; return
    for i in range(1, len(l)):
        for r in pairings(l[1:i] + l[i + 1:]): yield [(l[0], l[i])] + r


def average(t, sc, d):
    """prod_i (a_i + v_i.l_T), averaged over d - 2 transverse dimensions (r = 0). For r = 2 every v_i is 0 (4-dimensional ends)."""
    num = 1; pend = []
    for a, v in sc:
        if any(x != 0 for x in v): pend.append((a, v))
        else: num = num * a
    tot = 0
    for S in itertools.product((0, 1), repeat=len(pend)):
        V = [p[1] for p, s in zip(pend, S) if s]; r = 1
        if len(V) % 2: continue
        for p, s in zip(pend, S): r = r if s else r * p[0]
        if V:
            nrm = 1
            for m in range(len(V) // 2): nrm = nrm * (d - 2 + 2 * m)
            r = r * t.lsq ** (len(V) // 2) / nrm * sum(np.prod([-(V[i][0] * V[j][0] + V[i][1] * V[j][1]) for i, j in P]) for P in pairings(list(range(len(V)))))
        tot = tot + r
    return num * tot, len(pend) > 0


# ---------------------------------------------------------------- Dirac words [N.U8], [N.U11], [N.E1]
def _gam():
    s0 = np.eye(2); X = np.array([[0, 1], [1, 0]]); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1])
    return [np.kron(Z, s0)] + [np.kron(1j * Y, s) for s in (X, Y, Z)]
GAM = _gam()


def slash(v):
    if any(hasattr(x, 'free_symbols') for x in v): raise OutOfScope('symbolic word: use traceWord')
    v0, v3 = (v[0] + v[1]) * rt, (v[0] - v[1]) * rt
    return v0 * GAM[0] - v[2] * GAM[1] - v[3] * GAM[2] - v3 * GAM[3]


def cdr(word, d, t):
    """l_T ... l_T -> lsq/(d-2) (gamma^a . gamma_a - n . nb - nb . n) for r = 0; lsq/(d-4) (... + e1 . e1 + e2 . e2) for r = 2 [N.E1]."""
    pos = [i for i, x in enumerate(word) if x is LT]
    if not pos: return [(1, word)]
    if len(pos) % 2: return []
    if len(pos) > 2: raise OutOfScope('four l_T in one Dirac word')
    i, j = pos; put = lambda a, b: word[:i] + [a] + word[i + 1:j] + [b] + word[j + 1:]
    c = t.lsq / (d - (4 if t.extra else 2)); lab = ('idx', 'cdr')
    out = [(c, put(lab, lab)), (-c, put(N, NB)), (-c, put(NB, N))]
    if t.extra: out += [(c, put(e, e)) for e in ((0, 0, 1, 0), (0, 0, 0, 1))]
    return out


def elim(c, word, d):
    """innermost Lorentz pair removed with gamma^a S x gamma_a = 2 x S - (gamma^a S gamma_a) x, gamma^a gamma_a = d."""
    isx = lambda a: isinstance(a, tuple) and a[0] == 'idx'
    best = None
    for i, a in enumerate(word):
        if isx(a):
            j = next(j for j in range(i + 1, len(word)) if word[j] == a) if a in word[i + 1:] else None
            if j is not None and (best is None or j - i < best[1] - best[0]): best = (i, j)
    if best is None: return [(c, word)]
    i, j = best; a = word[i]
    if j == i + 1: return elim(c * d, word[:i] + word[j + 1:], d)
    x = word[j - 1]
    return elim(2 * c, word[:i] + [x] + word[i + 1:j - 1] + word[j + 1:], d) + elim(-c, word[:j - 1] + [a, x] + word[j + 1:], d)


def words(t, chain, d):
    """product of flat lines -> label-free words with 4-vectors only"""
    out = []
    for ch in itertools.product(*chain):
        c, w = 1, []
        for x in ch: c = c * x[0]; w = w + list(x[1:])
        if any(isinstance(x, (int, float, complex)) and x == 0 for x in (c,)): continue
        for c1, w1 in cdr(w, d, t): out += elim(c * c1, w1, d)
    return out


def flatMatD(t, chain, d):
    M = np.zeros((4, 4), complex)
    for c, w in words(t, chain, d):
        m = np.eye(4)
        for v in w: m = m @ slash(v)
        M = M + c * m
    return M


def traceWord(w):
    """Dirac trace of 4-vectors, tr 1 = 4 (used for closed lines and in the symbolic check)"""
    if not w: return 4
    if len(w) % 2: return 0
    return sum((-1) ** (i - 1) * dot(w[0], w[i]) * traceWord(w[1:i] + w[i + 1:]) for i in range(1, len(w)))


def quarkChains(t):
    """fermion flow: out-quark half-edges from the target's quark leg back to the target; closed lines separately."""
    q = [h for h in range(t.nH) if t.field[h][0] == 'q']; op, used = [], set()
    def walk(h):
        r = [h]
        while True:
            used.add(r[-1]); v = t.vtx[t.pair[r[-1]]]
            if t.kind[v] == 'T': return r, True
            n = next(x for x in t.hList(v) if t.field[x][0] == 'q')
            if n == h: return r, False
            r.append(n)
    for h in q:
        if t.kind[t.vtx[h]] == 'T': op.append(walk(h)[0])
    cl = []
    for h in q:
        if h not in used: cl.append(walk(h)[0])
    return op, cl


def quarkLineD(t, ho, I=1j):
    """[GE.E22]: 1 on target legs; positive-energy slash on a cut line; +-i p-slash/(p^2 +- i eta) else."""
    hi = t.pair[ho]
    if 'T' in (t.kind[t.vtx[ho]], t.kind[t.vtx[hi]]): return [(1,)]
    L = t.side[t.vtx[ho]]
    if t.isCut(ho): return momLine(t.mom[ho if L else hi])
    c = (I if L else -I) / feynmanDenom(t, L, sqD(t, ho))
    return [(c * a, b) for a, b in momLine(t.mom[ho])]


def lorentzNetD(t, d, ends, I=1j, sided=True, slots={}, tgtline=None, trace=None):
    """sum over the choices of terms for gluon lines, ggg vertices and the operator pair, of
    coefficients * d^(closed cycles) * product of scalar products * Dirac chains.
    ends: target half-edge -> 4-vector (tgtGluonEntry [GE.E24m]). Returns a number, or the 4x4 matrix of the open quark chain.
    tgtline: (h, h', terms) joins two target legs by a density in d dimensions; trace: word that closes the open chain (symbolic use)."""
    G = [h for h in range(t.nH) if t.field[h] == 'g' and t.kind[t.vtx[h]] != 'T']
    isT = lambda h: t.kind[t.vtx[h]] == 'T'
    vc0, coef = {}, 1
    for h in G:
        k = t.kind[t.vtx[h]]
        if k == 'eik': vc0[h] = ('lin', vec(N)); coef = coef * eikVertexCoef(t, t.vtx[h], I)
        elif k == 'qqg': vc0[h] = ('slot', h)
        elif k not in ('ggg', 'op'): raise OutOfScope(k)
    choices, L0 = [], {}
    for h in G:
        if isT(t.pair[h]):
            if t.pair[h] in ends: L0[h] = ('lin', vec(ends[t.pair[h]]))
        elif h < t.pair[h]: choices.append([('line', h, t.pair[h], x) for x in gluonTermsD(t, h, I)])
    if tgtline: choices.append([('line', tgtline[0], tgtline[1], x) for x in tgtline[2]])
    for v in t.verts('ggg'): choices.append([('ggg',) + x for x in gggTermsD(t, v, slots.get(v, (0, 1, 2)), sided)])
    oL, oR = sorted(t.verts('op'), key=lambda v: not t.side[v]); gL, gR = t.find(oL, 'g'), t.find(oR, 'g')
    choices.append([('op', gL, gR, x) for x in gluonOpTerms(t, gL, gR)])
    opn, closed = quarkChains(t)
    if len(opn) > 1: raise OutOfScope('several open chains')
    total = 0
    for ch in itertools.product(*choices):
        vc, lc, c, extra = dict(vc0), dict(L0), coef, [[]]
        for x in ch:
            if x[0] == 'ggg':
                _, a, (h1, h2), h3, lin = x; c = c * a; vc[h1], vc[h2], vc[h3] = ('lab', h2), ('lab', h1), ('lin', lin)
            else:
                _, h1, h2, y = x; side = vc if x[0] == 'op' else lc; c = c * y[0]
                side[h1], side[h2] = (('lab', h2), ('lab', h1)) if y[1] is LABEL else (('lin', y[1]), ('lin', y[2]))
                if len(y) == 4: extra = [[z] for z in y[3]]
        cyc, paths = follow(vc, lc)
        c = c * d ** cyc
        slot, sc = {}, []
        for n, (a, b) in enumerate(paths):
            if a[0] == b[0] == 'lin': sc.append(scalar(t, a[1], b[1]))
            elif a[0] == b[0] == 'slot': slot[a[1]] = slot[b[1]] = [(1, ('idx', n))]
            else: s, l = (a, b) if a[0] == 'slot' else (b, a); slot[s[1]] = l[1]
        s = 0
        for e in extra:
            r, pend = average(t, sc + [(0, [z[0] * w for w in scalar(t, *z[1])[1]]) for z in e], d)
            if pend and (opn or closed): raise OutOfScope('r = 0: l_T shared between scalar products and a Dirac chain')
            s = s + r
        if isinstance(s, (int, float, complex)) and s == 0: continue
        def line(hs, close):
            out = []
            for i, ho in enumerate(hs):
                fac = [quarkLineD(t, ho, I)]
                if i or close:
                    v = t.vtx[ho]; g = (I if t.side[v] else -I) * gs(); h = t.find(v, 'g')
                    fac.append([(g * a, b) for a, b in slot[h]])
                out = fac + out                                # rows at the end of the flow [GE.E24f]
            return out
        for hs in closed: s = s * -1 * sum(a * traceWord(w) for a, w in words(t, line(hs, True), d))
        if opn and trace is not None: s = s * sum(a * traceWord(w) for a, w in words(t, [[(1, trace)]] + line(opn[0], False), d))
        elif opn: s = s * flatMatD(t, line(opn[0], False), d)
        total = total + c * s
    return total * eikLinesD(t, I)


def gluonOpPre(t, amp, d, legs, **kw):
    """sum over the target's colours and indices of colour * T.amp * lorentzNetD, without the labelling factor 1/(nV! nH!) (a class has 1/|Aut|).
    legs: target half-edges in the order of T.amp; amp: (colour tensor, Lorentz tensor). For quark legs the Lorentz tensor is Phi[quark leg, antiquark leg]."""
    colT, M = amp
    C = np.sum(gluonColorD(t, legs, kw.get('slots', {})) * colT)
    if t.field[legs[0]] != 'g': return C * np.sum(np.asarray(M).T * lorentzNetD(t, d, {}, **kw))
    if abs(C) < 1e-14: return 0.
    tot = 0
    for mu in itertools.product(range(4), repeat=len(legs)):
        if M[mu] != 0: tot = tot + M[mu] * lorentzNetD(t, d, {h: BASIS[m] for h, m in zip(legs, mu)}, **kw)
    return C * tot
