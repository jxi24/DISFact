#!/usr/bin/env python3
"""Library for NOTES/design-gluon-pdf.md: graphs of the gluon operator (basis of B44 (a)) and one evaluator for all of them.

Enumeration: the predicates of [G.16], [G.21], [G.20c] from p4_k2_classify.py, plus the contact endpoint {g, g, eikonal}.
Evaluator: product over vertices and lines, Feynman gauge, D = d - i g T A (Q4), g = 4 pi (so values are coefficients of a_s^{k/2}).
Metric (+,-,-,-), n.v = v^+ = (v0+v3)/sqrt2. Four integer dimensions: enough for poles, not for O(eps) terms (gluon_pdf_check_d.py widens the arrays to 5, 6, 7).
A graph is evaluated from half-edge data; vertex legs are read in the order given, so relabelling can be tested."""
import importlib.util, os
from math import pi, sqrt
import numpy as np

_s = importlib.util.spec_from_file_location('cls', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p4_k2_classify.py'))
C = importlib.util.module_from_spec(_s); _s.loader.exec_module(C)
import itertools
g_s = 4 * pi


# ------------------------------------------------------------ graphs
def enumerate_gluon(k, contacts=True, tleg=True):
    """Classes modulo relabelling and flavour names: list of (graph, contact vertices)."""
    found = {}
    for nc in range(min(k, 2) + 1 if contacts else 1):
        for cs in itertools.combinations((1, 2), nc):
            for _, ks in C.multisets(k - nc, False):
                kinds = [C.T, C.OP, C.OP] + ks
                slots = [i for i, x in enumerate(kinds) if x in C.HASF]
                for sd in itertools.product([True, False], repeat=len(ks)):
                    sides = [True, True, False] + list(sd)
                    for fl in C.growth(len(slots)):
                        fm, hs = dict(zip(slots, fl)), []
                        for v, x in enumerate(kinds):
                            if v:
                                sig = (['g', 'g', 'e'] if v in cs else ['g', 'e']) if x == C.OP else C.signature(x, fm.get(v))
                                hs += [(v, f) for f in sig]
                        for m in C.matchings(hs):
                            g = C.G(kinds, sides, m)
                            if C.connected(g) and C.wilson_ok(g) and not (tleg and C.leg_correction(g)):
                                found.setdefault(C.canon(g), (g, cs))
    return list(found.values())


def legs(g):
    s = {True: '', False: ''}
    for e in g.edges:
        for (v, _), (w, f) in (e, e[::-1]):
            if v == 0: s[g.sides[w]] += C.dual(f)[0].replace('Q', 'q~')
    return '/'.join(''.join(sorted(s[x])) or '-' for x in (True, False))


# ------------------------------------------------------------ algebra
gm = np.diag([1., -1, -1, -1]); s2 = sqrt(2)
nlow = np.array([1, 0, 0, 1]) / s2                          # n_mu A^mu = A^+
nup = np.array([1, 0, 0, -1]) / s2
I2, X = np.eye(2), np.array([[0, 1], [1, 0]]); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1., -1])
GU = np.array([np.kron(Z, I2)] + [np.kron(1j * Y, s) for s in (X, Y, Z)])          # gamma^mu
GL = np.einsum('mn,nab->mab', gm, GU)
sl = lambda p: np.einsum('m,mab->ab', p, GL)
gplus = np.einsum('m,mab->ab', nlow, GU)
lam = np.zeros((8, 3, 3), complex)
for i, (a, b) in enumerate([(0, 1), (0, 2), (1, 2)]):
    k = [0, 3, 5][i]
    lam[k][a, b] = lam[k][b, a] = 1; lam[k + 1][a, b] = -1j; lam[k + 1][b, a] = 1j
lam[2] = np.diag([1, -1, 0]); lam[7] = np.diag([1, 1, -2]) / sqrt(3)
t = lam / 2
f = np.real(-2j * np.einsum('aij,bjk,cki->abc', t, t, t) + 2j * np.einsum('bij,ajk,cki->abc', t, t, t))
dj = np.zeros((2, 4)); dj[0, 1] = dj[1, 2] = 1              # A^j from A^mu
CA, CF, TR = 3., 4 / 3, .5
plus = lambda v: (v[0] + v[3]) / s2
dot = lambda a, b: a @ gm @ b
def lc(p, m, x=0., y=0.): return np.array([(p + m) / s2, x, y, (p - m) / s2])


def linear(q, K=None):
    """i-th component of the endpoint: -i (K^+ A^j - q^j A^+), q absorbed; K = q (B44 (a)) or the total momentum (Collins Fig. 7.12)."""
    return -1j * (plus(q if K is None else K) * dj - np.outer(q[1:3], nlow))


def v3(p, q, r):
    """ggg for momenta flowing in, fields A^mu as arguments (lower slots): g f^{abc} [g(p-q) + ...]."""
    lo = [gm @ x for x in (p - q, q - r, r - p)]
    return (np.einsum('mn,r->mnr', gm, lo[0]) + np.einsum('nr,m->mnr', gm, lo[1]) + np.einsum('rm,n->mnr', gm, lo[2]))


# ------------------------------------------------------------ evaluator
class Val:
    """edges: list of ((v, field), (w, field)), order free. T: function (list of legs) -> tensor. mom: {edge index: momentum from end 0 to end 1}."""
    def __init__(s, g, cs, rule='a', edges=None, order=None):
        s.g, s.cs, s.rule = g, cs, rule
        s.E = list(edges or g.edges)
        s.hs = [(i, x) for i in range(len(s.E)) for x in (0, 1)]
        if order: s.hs = [s.hs[i] for i in order]
        s.at = {v: [h for h in s.hs if s.E[h[0]][h[1]][0] == v] for v in range(g.n)}
    fld = lambda s, h: s.E[h[0]][h[1]][1]
    vtx = lambda s, h: s.E[h[0]][h[1]][0]
    other = lambda s, h: (h[0], 1 - h[1])

    def route(s, fixed):
        """momenta of all lines from {edge: momentum 0->1}; conservation at every vertex except the target."""
        n, rows, rhs = len(s.E), [], []
        for v in range(1, s.g.n):
            r = np.zeros(n)
            for h in s.at[v]: r[h[0]] += 1 if h[1] else -1
            rows.append(r); rhs.append(np.zeros(len(gm)))
        for e, p in fixed.items():
            r = np.zeros(n); r[e] = 1; rows.append(r); rhs.append(p)
        A = np.array(rows)
        assert np.linalg.matrix_rank(A) == n, 'loop momentum missing'
        x, *_ = np.linalg.lstsq(A, np.array(rhs), rcond=None)
        assert np.abs(A @ x - np.array(rhs)).max() < 1e-7 * (1 + np.abs(x).max())
        s.p = x

    def inn(s, h):
        """momentum flowing into the vertex of h; reversed on the right (mirror amplitude)."""
        q = s.p[h[0]] * (1 if h[1] else -1)
        return q if s.g.sides[s.vtx(h)] else -q

    def absorbed(s, v, came):
        """plus momentum absorbed by the Wilson line from vertex v outwards (B94)."""
        tot = 0.
        while s.g.kinds[v] == C.EIK:
            tot += plus(s.inn([h for h in s.at[v] if s.fld(h) == 'g'][0]))
            out = [h for h in s.at[v] if s.fld(h) == 'e' and h[0] != came][0]
            came, v = out[0], s.vtx(s.other(out))
            if s.g.cut(s.E[came]): break
        return tot

    def to_cut(s, v, came):
        """does the Wilson line from vertex v, away from edge `came`, reach the cut (and not the operator)?"""
        while s.g.kinds[v] == C.EIK:
            out = [h for h in s.at[v] if s.fld(h) == 'e' and h[0] != came][0]
            if s.g.cut(s.E[out[0]]): return True
            came, v = out[0], s.vtx(s.other(out))
        return False

    def value(s, target, den=True, eta=0.):
        """contracted product of all vertices and lines; den=False leaves out the denominators of uncut gluons."""
        g, ops, ix, new = s.g, [], {}, itertools.count()
        for h in s.hs:
            c = s.fld(h)[0]
            ix[h] = [next(new)] if c == 'e' else [next(new), next(new)]
        J = next(new)
        for v in range(1, g.n):
            L, k = g.sides[v], g.kinds[v]
            cc = (lambda x: x) if L else np.conj
            G = [h for h in s.at[v] if s.fld(h) == 'g']; Ei = [h for h in s.at[v] if s.fld(h) == 'e']
            if k == C.OP and v not in s.cs:
                K = None
                if s.rule == 'collins':
                    q = s.inn(G[0]); far = s.vtx(s.other(Ei[0]))
                    K = q + nup * 0
                    ab = 0. if g.cut(s.E[Ei[0][0]]) else s.absorbed(far, Ei[0][0])
                    K = lc(plus(q) + ab, 0)
                ops += [cc(linear(s.inn(G[0]), K)), [J, ix[G[0]][1]], np.eye(8), [ix[Ei[0]][0], ix[G[0]][0]]]
            elif k == C.OP:
                b, c = G
                ten = np.einsum('m,jn->jmn', nlow, dj) - np.einsum('n,jm->jmn', nlow, dj)
                ops += [g_s * f, [ix[Ei[0]][0], ix[b][0], ix[c][0]], ten, [J, ix[b][1], ix[c][1]]]
            elif k == C.EIK:
                # inner (operator side) and outer eikonal half-edge
                def inner(h):
                    w, came = s.vtx(s.other(h)), h[0]
                    if g.cut(s.E[came]): return False
                    while g.kinds[w] == C.EIK:
                        o = [x for x in s.at[w] if s.fld(x) == 'e' and x[0] != came][0]
                        came, w = o[0], s.vtx(s.other(o))
                        if g.cut(s.E[came]): return False
                    return True
                i, o = sorted(Ei, key=lambda h: not inner(h))
                ops += [cc(1j * g_s * -1j * f), [ix[G[0]][0], ix[o][0], ix[i][0]], nlow, [ix[G[0]][1]]]
            elif k == C.GGG:
                a, b, c = G
                ops += [g_s * f, [ix[a][0], ix[b][0], ix[c][0]], v3(*[s.inn(h) for h in G]), [ix[a][1], ix[b][1], ix[c][1]]]
            elif k == C.QQG:
                o = [h for h in s.at[v] if s.fld(h)[0] == 'q'][0]; i = [h for h in s.at[v] if s.fld(h)[0] == 'Q'][0]
                ops += [(1j if L else -1j) * g_s * t, [ix[G[0]][0], ix[o][0], ix[i][0]], GL, [ix[G[0]][1], ix[o][1], ix[i][1]]]
            else:
                raise NotImplementedError(k)
        tl = []
        for n, e in enumerate(s.E):
            h, w = (n, 0), (n, 1); cut = g.cut(e); L = g.sides[s.vtx(h)]; p = s.p[n]
            if 0 in (s.vtx(h), s.vtx(w)):
                tl.append(w if s.vtx(h) == 0 else h); continue
            i = 1j if L else -1j
            if s.fld(h) == 'e':
                if cut: fac = 1.
                else:
                    # the far end is the one nearer to the cut
                    a, b = s.vtx(h), s.vtx(w)
                    far = b if g.kinds[a] == C.OP else a if g.kinds[b] == C.OP else None
                    if far is None:
                        far = b if s.to_cut(b, n) else a
                    fac = i / (-s.absorbed(far, n) + (1j if L else -1j) * eta)
                ops += [fac * np.eye(8), [ix[h][0], ix[w][0]]]
            elif s.fld(h) == 'g':
                fac = -1. if cut else -i / (dot(p, p) + i * eta if den else 1.)
                ops += [np.eye(8), [ix[h][0], ix[w][0]], fac * gm, [ix[h][1], ix[w][1]]]
            else:
                a, b = (h, w) if s.fld(h)[0] == 'q' else (w, h)       # quark flows a -> b
                q = p if a == h else -p
                ops += [np.eye(3), [ix[b][0], ix[a][0]], (1. if cut else i / (dot(q, q) + i * eta)) * sl(q), [ix[b][1], ix[a][1]]]
        tl.sort(key=lambda h: (not g.sides[s.vtx(h)],) if target.stable else 0)
        ops += target(s, tl, ix)
        return np.einsum(*ops, [], optimize='greedy') / C.aut(g)


class Pair:
    """two target legs: gluons M^{mu nu} delta_ab / 8, or quarks Phi delta_ij / 3."""
    stable = True
    def __init__(s, M, quark=False): s.M, s.q = np.asarray(M, complex), quark
    def __call__(s, V, tl, ix):
        l, r = tl
        n = 3 if s.q else 8
        return [np.eye(n) / n, [ix[l][0], ix[r][0]], s.M, [ix[l][1], ix[r][1]]]
