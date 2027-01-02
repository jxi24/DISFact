"""#395/#396 labelled pre-integrands at d=4, unit electric charge, eta=0.

Run python3 -B scripts/gluon_labelled_check.py (NumPy). Enumerate the g/g
classes with a DIS region or one cut spectator in a fermion PDF. Sample
labellings of each, use canonical routing and the label factor 1/(nV! nH!),
then weight a representative by its orbit size. Compare to the six-axis
engine used in #393 before the radial integral. The two ladder projections
also use gluon_pointwise.fixedk with its pointwise weight. These are Python
models, with no class completeness proof, Lean execution or integration.
"""
from math import factorial, pi, sqrt
import random

import numpy as np

import gluon_fusion_lib as ref
import gluon_pdf_lean_defs as D
import p4_k2_classify as C
import gluon_pointwise as point

ETA = np.array([1., -1., -1., -1.])
G = np.array(D.GAM)
N = np.array([1., 0., 0., -1.])/sqrt(2)
GS = 4*pi
Q2 = 5.


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-9, atol=1e-9)


def lc(v):
    return (ref.plus(v), (v[0]-v[3])/sqrt(2), v[1], v[2], 0.)


def labelled(g, rng, k, q, p, pdf, projected=False, collinear=False):
    """[GE.7] Pin the target and a physical cut, in canonical coordinates."""
    L = C.labelled(g, rng)
    vp, v, f, pair, kind, side = L
    avoid = set() if pdf else {vp[w] for A in C.regions(g) for w in A}
    chords, loop, photon, cut, _ = C.route(L, avoid, root_off=True, photon_first=True)
    assert len(chords) == 2
    # p4_k2_classify uses the opposite photon source convention to qSource.
    qc = -np.asarray(photon)
    legs = sorted([h for h in range(len(v)) if kind[v[h]] == C.T],
                  key=lambda h: not side[v[pair[h]]])
    assert [side[v[pair[h]]] for h in legs] == [True, False]
    cuts = [h for h in range(len(v)) if cut(h) and side[v[h]] and C.isq(f[h])]
    pin = cuts[0] if pdf else next(h for h in cuts if f[h] == 'q0')
    if collinear:
        pin, = [h for h in cuts if kind[v[h]] == C.QQG]
    physical = k
    if projected:
        k = ref.lc(ref.plus(k), 0.)
    rows = [legs[0], pin]
    loops = np.linalg.solve(np.asarray(loop)[rows], np.stack([k, p])-qc[rows, None]*q)
    momenta = loop @ loops + qc[:, None]*q
    close(momenta[legs], [k, -k])
    close(momenta[pair], -momenta)
    for w in range(g.n):
        source = (1 if side[w] else -1) if kind[w] == C.CUR else 0
        close(momenta[np.asarray(v) == w].sum(axis=0), source*q)
    if pdf:
        e, = [h for h in range(len(v)) if cut(h) and side[v[h]] and f[h] == 'e']
        close(momenta[e], k-p)
    else:
        other, = [h for h in cuts if h != pin]
        close(momenta[other], k+q-p)
    # [RG.11.d3–5] Lift the on-shell point to the physical target and
    # project loop coordinates only on lines wholly outside each region.
    if projected:
        j, = np.flatnonzero(loop[legs[0]])
        loops[j] += (physical-k)/loop[legs[0]][j]
    momenta = loop @ loops + qc[:, None]*q
    # Substitutions compose per line. A previous projection of a loop at
    # the hard cut does not affect its use at the other two propagators.
    applied = np.zeros_like(loop, dtype=bool)
    for A in ([avoid] if collinear else []) + ([{vp[0]}] if projected else []):
        attach = [h for h in range(len(v)) if v[h] in A and v[pair[h]] not in A]
        inflow = np.any(np.asarray(loop)[attach], axis=0)
        internal = [h for h in range(len(v)) if v[h] not in A and v[pair[h]] not in A]
        for j in np.flatnonzero(inflow):
            sub = ref.lc(ref.plus(loops[j]), 0.)
            active = [h for h in internal if not applied[h, j]]
            momenta[active] += np.asarray(loop)[active, j, None]*(sub-loops[j])
            applied[active, j] = True
    close(momenta[legs], [physical, -physical])
    t = D.Term(kind, side, v, f, pair, list(map(lc, momenta)), ref.plus(k))
    return t, legs


def colour(t, legs, anti):
    """[GE.E25] Contract the line deltas by sharing an einsum index."""
    edge = lambda h: min(h, t.pair[h])
    args = []
    for v, kind in enumerate(t.kind):
        if kind == C.T:
            continue
        if kind == C.OP:
            args.extend([np.eye(3), list(map(edge, t.hList(v)))])
            continue
        if kind == C.EIK:
            inf, near = sorted([h for h in t.hList(v) if t.field[h] == 'e'],
                               key=lambda h: not t.isCut(h))
            op = t.vtx[t.pair[near]]
            toward = any(t.field[h] == 'q0' for h in t.hList(op))
            row, col = (near, inf) if toward else (inf, near)
        else:
            row, col = t.find(v, 'q0'), t.find(v, 'Q0')
        if kind == C.CUR:
            args.extend([np.eye(3), [edge(row), edge(col)]])
        else:
            sign = -1 if anti and kind == C.EIK else 1
            args.extend([sign*D.T3, [edge(t.find(v, 'g')), edge(row), edge(col)]])
    return np.einsum(*args, list(map(edge, legs)))


def path(t, pdf):
    """[G.37.E18, GE.E32f1] Follow outgoing quark edges once."""
    edges = [h for h in range(t.nH) if t.field[h] == 'q0']
    h = next(h for h in edges if t.kind[t.vtx[h]] == C.OP) if pdf else min(edges)
    hs = []
    while h not in hs:
        hs.append(h)
        v = t.vtx[t.pair[h]]
        if t.kind[v] == C.OP:
            break
        h = t.find(v, 'q0')
    assert set(hs) == set(edges)
    if not pdf:
        assert h == hs[0]
        hs = hs[1:] + hs[:1]
    # [GE.E12b] Count right-to-left steps including the PDF junction.
    sides = [t.side[t.vtx[h]] for h in hs]
    if pdf:
        sides.append(t.side[v])
    assert sum(not a and b for a, b in zip(sides, sides[1:]+sides[:1])) == 1
    return hs


def spin(t, legs, pdf, P, q, collinear=False):
    """Full spin tensor, including vertices and propagators, before T.amp."""
    hs = path(t, pdf)
    lines = {}
    for h in hs:
        c, v = D.quarkLineD(t, h)[0]  # no regulated component
        lines[h] = c*D.slash(v)
    slots = {t.vtx[t.pair[h]]: i for i, h in enumerate(legs)}
    signs = [1j if s else -1j for s in t.side]
    # Vectorize both independent target basis slots.
    slot = [G[:, None], G[None, :]]

    def word(photon):
        if collinear:
            # [GE.E24u′] Rotate at the departure from the collinear
            # region (on the right for the charge-conjugate ladder).
            start, = [j for j, h in enumerate(hs) if t.kind[t.vtx[h]] == C.QQG
                      and t.kind[t.vtx[t.pair[h]]] == C.CUR]
            a, b, c, e = hs[start:]+hs[:start]
            def vertex(h):
                v = t.vtx[h]
                return signs[v]*(photon if t.kind[v] == C.CUR else GS*slot[slots[v]])
            hard = vertex(c) @ lines[b] @ vertex(b)
            coll = lines[a] @ vertex(a) @ lines[e] @ vertex(e) @ lines[c]
            return (np.trace((G[0]-G[3]) @ hard) *
                    np.trace((G[0]+G[3]) @ coll, axis1=-2, axis2=-1) / 8)
        m = np.eye(4)
        for h in hs:
            v = t.vtx[h]
            if t.kind[v] == C.CUR:
                m = signs[v]*photon @ m
            elif t.kind[v] == C.QQG:
                m = signs[v]*GS*slot[slots[v]] @ m
            m = lines[h] @ m
        if pdf:
            m = (G[0]+G[3])/(2*sqrt(2)) @ m
        return np.trace(m, axis1=-2, axis2=-1)

    if pdf:
        w = D.eikLinesD(t)
        for v in t.verts(C.EIK):
            w = w*signs[v]*GS*(N[:, None] if slots[v] == 0 else N[None, :])
        return w*word(None)
    metric = -sum(c*word(g) for c, g in zip(ETA, G))
    pp = word(D.slash(lc(P)))
    return np.stack([a*metric+b*pp for a, b in
                     (ref.split(4, P, q, Q2, i) for i in (1, 2))])/(4*pi)


def pdf_reference(k, p, M):
    """Pointwise counterpart of ref.pdfq before angular and radial integration."""
    r = k-p
    R = ref.sl(r)/ref.dot(r, r)
    J = (ref.GAM[0]+ref.GAM[3])/(2*sqrt(2))
    W = -N[:, None, None]*np.eye(8)/ref.plus(k)
    cov = M*np.outer(ETA, ETA)
    return np.array([[.5*np.einsum('aij,bji,ab->', J @ A @ ref.sl(p), B, cov)
                      for B in (ref.GAM[:4] @ R, W)] for A in (R @ ref.GAM[:4], W)])


def index(t, legs, pdf):
    if pdf:
        return tuple(int(t.kind[t.vtx[t.pair[h]]] == C.EIK) for h in legs)
    h, = [h for h in range(t.nH) if t.field[h] == 'q0' and t.isCut(h) and t.side[t.vtx[h]]]
    return tuple(int(t.kind[t.vtx[e]] == C.QQG) for e in (h, t.pair[h]))


def classes(op):
    for g in C.enumerate_graphs(2, op is None, op).values():
        if C.legname(g) != 'g/g':
            continue
        if op is None and C.regions(g):
            yield g
        if op and sum(g.cut(e) and C.isq(e[0][1]) for e in g.edges) == 1:
            yield g


def compare(graphs, op, projected, k, M, colour_pair, rng, samples):
    pdf = op is not None
    K = ref.plus(k)
    P, q = ref.kin(.18, Q2, 0. if projected else 1.)
    hard = ref.lc(K, 0.) if projected else k
    cov = M*np.outer(ETA, ETA)
    if projected:
        w = np.eye(4)[1:3]+np.outer(k[1:3]/K, N)
        cov = np.pad(w @ cov @ w.T, 1)
        M = np.pad(ref.tilde(M, k)[1:3, 1:3], 1)
    if pdf:
        q = np.zeros(6)
        pt = np.array([.19, -.33])
        p = ref.lc(K-.12, pt @ pt/(2*(K-.12)), pt)
        oracle = pdf_reference(k, p, M)
    else:
        total = hard+q
        v = np.array([0., .6, .8, 0., 0., 0.])
        v -= total*ref.dot(v, total)/ref.dot(total, total)
        p = (total+v*sqrt(-ref.dot(total, total)/ref.dot(v, v)))/2
        traces = ref.traces(p[None], (total-p)[None], hard, q, P, M, 4)[..., 0]
        oracle = np.stack([traces @ ref.split(4, P, q, Q2, i) for i in (1, 2)], -1)/(4*pi)
    oracle *= GS**2 * .5*np.trace(colour_pair)
    found, values = set(), []
    for g in graphs:
        labels = factorial(g.n)*factorial(2*len(g.edges))
        orbit = labels//C.aut(g)
        assert orbit == labels
        class_values = []
        keys = set()
        for _ in range(samples):
            t, legs = labelled(g, rng, k, q, p, pdf, projected)
            key = index(t, legs, pdf)
            c = np.sum(colour(t, legs, op == 'Q0')*colour_pair)
            s = np.sum(spin(t, legs, pdf, P, q)*cov, axis=(-2, -1))
            value = c*s/labels
            close(orbit*value, oracle[key])
            keys.add(key)
            class_values.append(orbit*value)
        assert len(keys) == 1
        found.update(keys)
        values.append(np.mean(class_values, axis=0))
    assert len(values) == len(found) == 4
    close(sum(values), oracle.sum(axis=(0, 1)))


def ladders(graphs, rng, samples):
    """Cross-check the two trace products with the D1 pointwise oracle."""
    S = point.Setup(sqrt(Q2), -.21, (.32, -.14))
    P, q = ref.lc(*S.P0), ref.lc(*S.q0)
    lm, lt = np.array([.37]), np.array([[.24, -.11]])
    lp = point.on(lm, lt)[0]
    p = ref.lc(lp, lm[0], lt[0])
    K = point.X + lp
    k = ref.lc(K, S.km, S.kT)
    M = np.array([[.4, .2, -.3], [.8, .7, -.1], [.15, .23, .9]])
    refvals = point.fixedk('g', S, lm, lt, M, point.TT(M), point.TT(M))
    basis = np.array([N, np.eye(4)[1], np.eye(4)[2]])
    cases = [g for g in graphs if any(len(A) == 3 for A in C.regions(g))]
    assert len(cases) == 2
    for projected in (False, True):
        cov = (basis.T @ (point.TT(M) if projected else M) @ basis)*np.outer(ETA, ETA)
        for g in cases:
            labels = factorial(g.n)*factorial(2*len(g.edges))
            orbit = labels//C.aut(g)
            for _ in range(samples):
                t, legs = labelled(g, rng, k, q, p, False, projected, True)
                c = np.trace(colour(t, legs, False))/8
                s = np.sum(spin(t, legs, False, P, q, True)*cov, axis=(-2, -1))
                # fixedk includes the target profile and measure, but
                # strips couplings, colour and the overall DIS prefactor.
                value = orbit*(c*s/(4*pi)/labels)*point.prof(K)/(S.q0[1]*lm[0])
                close(value, .5*refvals[2+int(projected)][:, 0])
    print('Collinear and nested ladders passed both orientations')


def main():
    C.FULL_BLOB = True
    rng = random.Random(397)
    gen = np.random.default_rng(393)
    samples = 12
    for op in (None, 'q0', 'Q0'):
        graphs = list(classes(op))
        if not op:
            ladders(graphs, rng, samples)
        for d1 in (True, False):
            M = gen.normal(size=(4, 4))
            if d1:
                M[3, :] = -M[0, :]
                M[:, 3] = -M[:, 0]
            for projected in ([False] if op else [False, True]):
                compare(graphs, op, projected, ref.lc(.84, -.21, (.32, -.14)),
                        M, gen.normal(size=(8, 8)), rng, samples)
        print(op or 'DIS exact and D2', 'passed', len(graphs), 'classes')


if __name__ == '__main__':
    main()
