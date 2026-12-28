#!/usr/bin/env python3
"""Issue #266, step 1 of the antiquark ladder: region terms of the reversed ladder against those of the ladder (numerics, no proof).
Run: python3 -I scripts/antiquark_ladder_region.py      (numpy; a few seconds)

Claim: for every list of approximators T_{A1} T_{A2} ... (outermost first) with A in {T}, {T,x}, {T,y}, {T,x,y} that occurs in the region terms
of the ladder, preIntegrandD of the term on R(G) with target T equals preIntegrandD of the same term on G with the target
T^c, T^c(s0, s1) = sum_ab C[a,s0] C[s1,b] T(a, b) ([R.15a.3.p2.v142a] cjAmp).

ACCEPTANCE CRITERION (written before the first run, not to be changed afterwards).  PASS needs all of:
 (S) exact: at every step the pair projections, K marks and projected loops found on R(G) and on G are the same half-edges and
     loops, and the cut positions [GE.E24y3] on the two chains of length 5 are (a, b) and (4 - b, 4 - a);
 (N) for each of the 11 lists, 3 labellings, 2 random points, 3 complex d, F1 and F2, with a regulated transverse direction: the
     two values agree to 1e-9 relative; two values below 1e-12 x the size of the terms count as zero;
 (D) tr of gamma^+/2 with the two densities [H3.d4] of T^c and [GE.E33t] of T: equal to 1e-12;
 (Z) {T}, {T,x,y} and {T}{T,x,y} have nonzero values; every list with {T,x} or {T,y} is zero on both graphs;
 (C) controls, each with a mismatch > 1e-3 relative on at least one list: target T^t (legs exchanged, no C); one C left out; wrong
     sign of l_T on the uncut quark lines left of the cut of R(G) only; propagator lines of R(G) read against the flow left of the cut only.

Changes after the first run (criterion above untouched; that run reported FAIL): two tests asked for the side of the target vertex, which is
always left, instead of the side of the far end of the target leg.  So the quark graph used the antiquark index order, and antiquark
graphs were counted as quark ladders.
RESULT: the script prints FAIL, because the criterion as written is not met.  (S), (N), (D), (Z) and three controls of (C) hold; the control "target
T^t" finds no mismatch.  It has no power here: the outer Dirac matrix of the ladder is the same on G and R(G) (the reversed word is the same
word), so exchanging the legs and conjugating with C give the same number.  The criterion and the verdict are left as they are.

Lead check (2026-12-28, by hand): on this graph the target meets one vector M = c gamma^+ or a slash, and C gamma C^-1 = -gamma^T gives
tr(M T^c) = tr(M^T T) = tr(M T^t).  So that control can never fail here, for any amplitude.  Added for information, not part of the criterion: the control
"same" (target T with neither C nor transposition), printed on the last line; it must find a mismatch.

Hand transliteration of [RG.11.d5]-[RG.11.d8], [GE.E24v], [GE.E24z2], [GE.E24z4], [GE.E26d], [GE.E26e]; the rest from antiquark_reversal.py.
[GE.E26d] is evaluated as [GE.E26e] with the cut (0, 4).  Not covered: hardPlus, the cut solution and the integrals (they do not read fields).
"""
import os, random, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import antiquark_reversal as A
P = A.P; V, N, NB = A.V, A.N, A.NB
gp, gm = A.fsmul(.5, [(1, (V(N),))]), A.fsmul(.5, [(1, (V(NB),))])        # gamma^+/2, gamma^-/2 [GE.E24z]
C = 1j * A.G4[2] @ A.G4[0]

class Reg:
    """A term: projected loops per vertex and per line, K marks, pairs."""
    def __init__(t, g, pt):
        t.g, t.pt, t.pairs, t.K = g, pt, [], set(); n = g.loops
        t.vs = [np.ones(n) for _ in range(g.nV)]; t.ls = [np.ones(n) for _ in g.R]
    def approx(t, S):                                                     # [RG.11.d8]
        g = t.g; hard = [h for h in g.R if g.vtx[h] not in S and g.vtx[g.pair[h]] in S]
        infl = np.array([0. if any(g.lc[h][j] for h in hard) else 1. for j in range(g.loops)])
        for v in range(g.nV):
            if v not in S: t.vs[v] = t.vs[v] * infl
        for h in g.R:
            if g.vtx[h] not in S and g.vtx[g.pair[h]] not in S: t.ls[h] = t.ls[h] * infl
        t.K |= {h for h in hard if g.fld[h] == 'g'}
        e = [[g.pair[h] for h in hard if P.isq(g.fld[h]) and g.left(h) == s and not g.iscut(h)] for s in (True, False)]
        assert len(e[0]) == len(e[1]) == 1
        p = (e[0][0], e[1][0])
        if not any(set(p) & set(q) for q in t.pairs): t.pairs = [p] + t.pairs
        return infl
    def lin(t, h, m): L = t.pt.L.copy(); L[:, 1:] *= m[:, None]; return t.pt.lin(t.g, h, L)
    def lt(t, h, m): return float(np.dot(np.array(t.g.lc[h]) * m, t.pt.dir))

def value(t, d, amp, wrong=None, anti=False):
    g, pt = t.g, t.pt; hs = g.chain(); assert len(hs) == 5
    mom = lambda h, m: [(1, (V(t.lin(h, m)),)), (t.lt(h, m), (('l',),))]
    def line(ho):                                                        # [GE.E22]
        left = g.left(ho); hi = g.pair[ho]
        if g.tgt(ho): return A.ONE
        if g.iscut(ho): h = ho if left else hi; return mom(h, t.ls[h])
        p = t.lin(ho, t.ls[ho]); l = t.lt(ho, t.ls[ho])
        f = A.conj(left, 1j) / (A.dot(p, p) + l * l * pt.lsq + (1 if left else -1) * 1j * pt.eta)
        r = mom(ho, t.ls[ho])
        if anti and left and wrong == 'lT': r[1] = (-r[1][0], r[1][1])
        if anti and left and wrong == 'flow': r = mom(hi, t.ls[hi])
        return A.fsmul(f, r)
    h = g.greps[0]; hp = g.pair[h]; assert g.iscut(h)                     # [GE.E23a], cut line
    n = [(1, (V(N),))]; vl = lambda k: mom(k, t.vs[g.vtx[k]])
    if h in t.K: ch = (-1 / A.dot(N, t.lin(h, t.vs[g.vtx[h]])), vl(h), n)
    elif hp in t.K: ch = (-1 / A.dot(N, t.lin(hp, t.vs[g.vtx[hp]])), n, vl(hp))
    else: ch = (-1, [(1, (('i', h),))], [(1, (('i', h),))])
    vert = lambda ho: A.vertex(pt, g, ho, {h: ch[1:]}, None)
    E = [x for ho in reversed(hs[1:]) for x in (line(ho), vert(ho))] + [line(hs[0])]
    cs = []
    for l, r in t.pairs:                                                  # [GE.E24y1]
        o, i = (l, r) if g.isout(l) else (r, l); cs.append((hs.index(o), hs.index(g.pair[i])))
    cs.sort(); assert all(x[0] < y[0] and y[1] < x[1] for x, y in zip(cs, cs[1:]))
    sl = lambda a, b: E[a:b + 1]; k = 4; o, nn = cs[0], cs[-1]
    pieces = [sl(2 * (k - nn[1]) + 1, 2 * (k - nn[0]) - 1) + [gm]]
    pieces += [sl(2 * (k - x[1]) + 1, 2 * (k - y[1])) + [gp] + sl(2 * (k - y[0]), 2 * (k - x[0]) - 1) + [gm] for x, y in zip(cs, cs[1:])]
    out = sl(0, 2 * (k - o[1])) + [gp] + sl(2 * (k - o[0]), 2 * k)
    res, sz = [], 0
    for mode in (0, 1):
        f = (lambda ts: A.subP(ts, g, pt.P)) if mode else (lambda ts: ts)
        ps = [f(A.prod(p)) for p in pieces + [out]]
        for p in ps:                                                      # closed labels [GE.E24z3]
            for _, w in p: assert all(w.count(a) == 2 for a in w if a[0] == 'i')
        M = [A.flatmat(p, d, pt.lsq) for p in ps]
        a = np.prod([np.trace(m) for m in M[:-1]])
        # quark: amp(spin of h0, spin of the end); antiquark: amp(spin of the end, spin of h0)
        res.append(a * (np.sum(amp * M[-1]) if g.left(hs[-1]) else np.sum(amp.T * M[-1])))
        sz += np.prod([A.size(p, pt.lsq, d) for p in ps]) * np.abs(amp).max()
    pre = abs(ch[0]) and ch[0] * (-1) ** g.sign() * A.colour(g, hs)
    return [pre * (-a * res[0] + b * res[1]) for a, b in (A.split(d, pt.P, pt.q, pt.Q, i) for i in (1, 2))], abs(pre) * sz, cs

LISTS = ['T', 'X', 'Y', 'B', 'TX', 'TY', 'TB', 'XB', 'YB', 'TXB', 'TYB']
def main():
    rng = random.Random(266); nr = np.random.default_rng(266); fails = []; worst = 0.; big = {}; ctl = {}
    G = [g for c, g in P.enumerate_graphs(2, True).items() if not P.leg_correction(g)]
    found = 0
    for q in G:
        labs = [P.labelled(q, rng) for _ in range(3)]
        for vp, vtx, fld, pair, kinds, sides in labs:
            U = {vp[v] for a in P.regions(q) for v in a}; g = A.Lab(vtx, fld, pair, kinds, sides, U)
            hs = g.chain()
            if hs is None or A.name(g) != 'ladder' or not g.left(g.pair[hs[0]]): continue
            found += 1; r = g.rev(); T = g.vtx[hs[0]]; x, y = g.vtx[hs[1]], g.vtx[hs[4]]
            if not g.sides[x] or g.sides[y]: fails.append('sides'); continue
            S = {'T': {T}, 'X': {T, x}, 'Y': {T, y}, 'B': {T, x, y}}
            for _ in range(2):
                pt = A.Term(g, rng, 'twobody', rng.uniform(.25, .75), dreg=True); pt.eta = .37
                amp = nr.normal(size=(4, 4)) + 1j * nr.normal(size=(4, 4))
                tc = C.T @ amp @ C.T; pt.L = pt.L + nr.normal(size=pt.L.shape)
                gpm = .5 * A.slash(N); dq, da = np.sum(gpm.T * tc), np.sum(gpm * amp)
                if abs(dq - da) > 1e-12: fails.append('density')
                for l in LISTS:
                    t, u = Reg(g, pt), Reg(r, pt)
                    for s in reversed(l):
                        if (t.approx(S[s]) != u.approx(S[s])).any() or t.pairs != u.pairs or t.K != u.K: fails.append('data ' + l)
                    for d in [4 - 2 * e for e in (.3 + .2j, -.41 + .07j, .013 - .3j)]:
                        a, sa, ca = value(t, d, tc); b, sb, cb = value(u, d, amp, anti=True)
                        if [(4 - j, 4 - i) for i, j in ca] != cb: fails.append('cuts ' + l)
                        for i in (0, 1):
                            m = max(abs(a[i]), abs(b[i])); sm = m < 1e-12 * max(sa, sb); e = 0 if sm else abs(a[i] - b[i]) / m
                            worst = max(worst, e); big[l] = max(big.get(l, 0), 0 if sm else m)
                            if e > 1e-9: fails.append('value %s F%d' % (l, i + 1))
                            for w in ('transpose', 'oneC', 'lT', 'flow', 'same'):
                                aa = {'transpose': amp.T, 'oneC': C.T @ amp, 'same': amp}.get(w, tc)
                                v1 = value(t, d, aa)[0][i]; v2 = value(u, d, amp, w, True)[0][i]; mm = max(abs(v1), abs(v2))
                                if mm > 1e-12 * max(sa, sb) and abs(v1 - v2) / mm > 1e-3: ctl.setdefault(w, set()).add(l)
    print('labelled ladders', found, ' worst relative difference %.1e' % worst)
    print('largest value per list', {k: float('%.3g' % v) for k, v in big.items()}); print('controls', {k: sorted(v) for k, v in ctl.items()})
    if found < 3: fails.append('no ladder')
    for l in LISTS:
        if ('X' in l or 'Y' in l) != (big.get(l, 0) == 0): fails.append('zero pattern ' + l)
    fails += ['control ' + w for w in ('transpose', 'oneC', 'lT', 'flow') if w not in ctl]
    print('for information: control "same" finds a mismatch:', 'same' in ctl)
    print('FAIL %d: %s' % (len(fails), sorted(set(fails))) if fails else 'PASS'); return bool(fails)

if __name__ == '__main__':
    sys.exit(main())
