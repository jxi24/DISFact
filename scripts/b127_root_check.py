#!/usr/bin/env python3
"""B127: root of the spanning tree [GE.7a'], old rule (photon vertex of smallest index) against the new one (smallest index
among those with a line off the target).  Paper-side check, no Lean is run.  Run: python3 -B scripts/b127_root_check.py [trials]
All kept DIS graphs k <= 2, random labellings.  Compared label by label: root, routing (chords, loop and q coefficients),
[GE.19a] entries, hard cut line [GE.E14n] of every region term, and |det| of the cut matrix of the solve loops [GE.E14g]."""
import sys, random
from collections import Counter
import p4_k2_classify as M
from b94_routing_check import hard, valid
from b99_lean_rules import pick_solve
import numpy as np
M.FULL_BLOB = True

def uvsubs(L, r):
    """[GE.19a] uvSubsOf: sorted (kind, set of lines)."""
    vp, vtx, fld, pair, kinds, sides = L; chords, lc, qc, iscut, tgt = r; out = []
    for j in range(len(chords)):
        ls = [h for h in range(len(vtx)) if h < pair[h] and lc[h][j]]
        if any(tgt(h) or iscut(h) for h in ls): continue
        ph = any(kinds[vtx[x]] in M.PHOTON for h in ls for x in (h, pair[h]))
        if len(ls) == 2 and any(M.isq(fld[h]) for h in ls) and any(fld[h] == 'g' for h in ls): out.append(('self', tuple(ls)))
        elif len(ls) == 3 and ph: out.append(('vertex', tuple(ls)))
    return sorted(out)

def expected(g):
    """The one-loop subgraphs [GE.19a] is meant to find, from the graph alone: uncut 2-line quark-gluon and 3-line photon-vertex cycles off the target."""
    es = [e for e in g.edges if e[0][0] and e[1][0] and not g.cut(e)]; n = 0
    q = lambda e: M.isq(e[0][1]); ends = lambda e: {e[0][0], e[1][0]}
    for i, a in enumerate(es):
        for j in range(i):
            b = es[j]
            if len(ends(a)) == 2 and ends(a) == ends(b): n += q(a) != q(b) and 'g' in (a[0][1], b[0][1])
            for c in es[:j]:
                V = ends(a) | ends(b) | ends(c)
                if len(V) == 3 and len({frozenset(ends(x)) for x in (a, b, c)}) == 3 and all(len(ends(x)) == 2 for x in (a, b, c)):
                    n += any(g.kinds[v] in M.PHOTON for v in V)
    return n

def detA(L, r):
    vp, vtx, fld, pair, kinds, sides = L; chords, lc, qc, iscut, tgt = r; n = len(chords)
    reps = [h for h in range(len(vtx)) if iscut(h) and sides[vtx[h]]]
    co = lambda h: next((j for j in range(n) if lc[h][j] and chords[j] in (h, pair[h])), None)
    tk = [co(h) for h in reps if co(h) is not None]; acc = []
    for h in reps:
        j = co(h)
        if j is None: j = next((j for j in range(n) if lc[h][j] and j not in acc and j not in tk), None)
        if j is not None and j not in acc: acc.append(j)
    rows = [lc[h] for h in reps]; l = pick_solve(rows, list(range(n)), acc)
    if len(l) != len(rows): return 0
    return round(abs(np.linalg.det(np.array([[x[j] for j in l] for x in rows], float).reshape(len(l), len(l)))))

def main(trials):
    rng = random.Random(127)
    for k in (0, 1, 2):
        gs = [g for g in M.enumerate_graphs(k, True).values() if not M.leg_correction(g)]
        c = Counter(); chg = []; worse = []; miss = []
        for g in gs:
            regs = M.regions(g); S = frozenset(v for A in regs for v in A); x = Counter(); want = expected(g)
            for _ in range(trials):
                L = M.labelled(g, rng); vp = L[0]; Sl = {vp[v] for v in S}
                old, new = M.route(L, Sl, True), M.route(L, Sl, True, True)
                assert valid(L, new, Sl)
                uo, un = uvsubs(L, old), uvsubs(L, new)
                x['routing'] += old[:3] != new[:3]; x['chords/loops'] += old[:2] != new[:2]
                x['old entry missing'] += len(uo) < want; x['new entry missing'] += len(un) < want
                x['entry lost'] += len(un) < len(uo); x['entry gained'] += len(un) > len(uo)
                x['entry other'] += len(un) == len(uo) and un != uo
                do, dn = detA(L, old), detA(L, new)
                x['det lost'] += do != 0 and dn == 0; x['det changed'] += do != dn
                for A in regs:
                    Al = {vp[v] for v in A}; ho, hn = hard(L, old, Al)[0], hard(L, new, Al)[0]
                    x['hard cut changed'] += ho != hn; x['hard cut worse'] += ho == ('q', 'hard') and hn != ho
            c += Counter({t: 1 for t in x if x[t]})
            c['with subdivergence'] += want > 0
            info = (M.show(g)[0], 'cut ' + ''.join('RL'[s] for s in g.sides[1:]), 'scope' if M.dis_chain(g) else '0', M.wall_zero(g) or 'nonzero', len(regs), {t: v for t, v in x.items() if v})
            if x['routing']: chg.append(info)
            if x['entry lost'] or x['det lost'] or x['hard cut worse']: worse.append(info)
            if x['new entry missing']: miss.append(info)
        print(f'=== k = {k}: {len(gs)} kept graphs, {trials} labellings each; graphs with ...:', dict(c))
        print('  entry still missing under the new rule, by scope/zero:', Counter(i[2:4] for i in miss))
        for t, l in (('WORSE', worse), ('root/routing changes', chg), ('new missing, in scope', [i for i in miss if i[2] == 'scope'])):
            print(' ', t, len(l), Counter((i[2], i[3], 'regions' if i[4] else 'no regions') for i in l))
            for i in l[:40]: print('     ', *i)
if __name__ == '__main__': main(int(sys.argv[1]) if len(sys.argv) > 1 else 60)
