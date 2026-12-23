#!/usr/bin/env python3
"""B94 item 4 (A): the routing [GE.7*] with quark lines first (NOTES/design-routing.md).  Paper-side check, no Lean is run.
Run: python3 -B scripts/b94_routing_check.py [trials]        parts 1-3 (standard library)
     python3 -B scripts/b94_routing_check.py --scan          part 4 (needs numpy)
1. Kept k = 2 DIS graphs, every region term, random labellings: which line [GE.E14n] `hardCut` puts on shell, old and new.
2. Which kept graphs change their routing, k = 0, 1, 2 (chords, loop and q coefficients compared label by label).
3. The new routing is a valid routing: Kirchhoff at every vertex, chords = loops, q avoids the region union, q unchanged.
4. New routing, struck / vertex / rung, Gamma and all region terms, vertices and half-edges numbered at random:
   a. each cut's integrand at fixed physical momenta (leg, gluon), up to a constant in l_T, is the same for all labellings (--old: with the old routing);
   b. infrared scan of b99_label_scan.py for the labelling with no q on the gluon.  By a. this covers all labellings: the others
      are the same function at l + q, where double precision cannot resolve l_T < 1e-3 (numerator error 1e-14 over l_T^4)."""
import itertools, random, sys
from collections import Counter
import p4_k2_classify as M

M.FULL_BLOB = True
T = M.T

def hard(L, r, Al):
    """[RG.11.d12], [GE.E14n]: ('field class', 'hard' | 'collinear') of the hard cut line, and the fields of the other chords."""
    vp, vtx, fld, pair, kinds, sides = L
    chords, lc, qc, iscut, tgt = r
    n = len(chords)
    cuts = [h for h in range(len(vtx)) if iscut(h) and sides[vtx[h]] and fld[h] != 'e']
    if len(cuts) == 1:
        k = next((j for j in range(n) if lc[cuts[0]][j] and chords[j] in (cuts[0], pair[cuts[0]])),
                 next((j for j in range(n) if lc[cuts[0]][j]), None))
    else:
        k = next((j for j in range(n) if any(kinds[vtx[h]] == T and lc[h][j] for h in range(len(vtx)))), None)
    dep = [h for h in cuts if k is not None and lc[h][k]]
    other = ''.join(sorted(fld[chords[j]][0].lower() for j in range(n) if j != k))
    if len(dep) != 1:
        return ('none', len(dep)), other
    h = dep[0]
    return (fld[h][0].lower(), 'hard' if vtx[h] not in Al and vtx[pair[h]] not in Al else 'collinear'), other

def valid(L, r, S):
    vp, vtx, fld, pair, kinds, sides = L
    chords, lc, qc, _, _ = r
    n = len(chords)
    ok = n == len(vtx) // 2 - len(kinds) + 1
    for v in range(len(kinds)):
        at = [h for h in range(len(vtx)) if vtx[h] == v]
        ok &= all(sum(lc[h][j] for h in at) == 0 for j in range(n))
        ok &= sum(qc[h] for h in at) == (0 if kinds[v] not in M.PHOTON else -1 if sides[v] else 1)
    ok &= all(lc[pair[h]] == [-x for x in lc[h]] and qc[pair[h]] == -qc[h] for h in range(len(vtx)))
    ok &= all(lc[chords[j]][i] == (i == j) for i in range(n) for j in range(n))
    return ok and all(qc[h] == 0 for h in range(len(vtx)) if vtx[h] in S)

def main(trials):
    rng = random.Random(94)
    for k in (0, 1, 2):
        gs = [g for g in M.enumerate_graphs(k, True).values() if not M.leg_correction(g)]
        res = {False: Counter(), True: Counter()}
        nterm = bad = nlab = 0; changed = []; badterms = []
        for g in gs:
            regs = M.regions(g); S = frozenset(v for A in regs for v in A)
            scope = 'scope' if M.dis_chain(g) else '0'
            nterm += len(regs); ch = 0; per = {(A, qf): Counter() for A in regs for qf in (False, True)}
            for _ in range(trials):
                L = M.labelled(g, rng); vp = L[0]; Sl = {vp[v] for v in S}
                r = {qf: M.route(L, Sl, qf) for qf in (False, True)}
                nlab += 1; bad += not valid(L, r[True], Sl) or r[True][2] != r[False][2]
                ch += r[True][:2] != r[False][:2]
                for A in regs:
                    for qf in (False, True):
                        per[A, qf][hard(L, r[qf], {vp[v] for v in A})] += 1
            for (A, qf), c in per.items():
                for x, m in c.items(): res[qf][scope, x] += m
                wz = M.wall_zero(g) or 'nonzero'
                if qf and (len({x[0] for x in c}) > 1 or any(x[0][1] != 'hard' for x in c)): badterms.append((scope, wz, M.show(g)[0], sorted(A), dict(c)))
            if ch: changed.append((ch, scope, len(regs), M.show(g)[0]))
        print(f'=== k = {k}: kept graphs {len(gs)}, region terms {nterm}, labellings {nlab}; invalid new routings or changed q: {bad}')
        for qf in (False, True):
            print('  new' if qf else '  old', 'hard line, fields of the other chords:')
            for x, m in sorted(res[qf].items(), key=str): print('      ', x, m)
        print(f'  region terms whose hard line is not always the hard quark or depends on the labelling: {len(badterms)}')
        for b in badterms: print('      ', b)
        print(f'  graphs whose routing changes for some labelling: {len(changed)} of {len(gs)}')
        for c in changed if k < 2 else []: print('       %d/%d %s regions %d  %s' % (c[0], trials, *c[1:]))
        if k == 2: print('      ', Counter((c[1], bool(c[2])) for c in changed))

def scan(old):
    import b99_lean_rules as R, b99_label_scan as B, b99_options_check as O
    R.G.quark_first = not old
    rng = random.Random(4); bad = 0
    def at(g, c, n, leg, glu):
        a, b = one(g, c, n, leg, glu), one(g, c, n, leg, [glu[0], glu[1] + 1, glu[2]])
        return None if a is None else a - b if c != 'R' else a
    def one(g, c, n, leg, glu):
        """Value (difference to l_T + (1, 0): the [LF.27a] arc constant, no function of l_T, depends on the chord's sign) at the physical momenta (minus, x, y) of the quark leg 8 -> 9 and of the gluon 10 -> 11."""
        phys = {0: leg, 8: leg, 10: glu}; quark = {4: [a - b for a, b in zip(leg, glu)]}         # only used by the old routing
        L = []
        for h in g.chords:
            m = g.names[h]; p = phys.get(m - m % 2, quark.get(m - m % 2))
            if p is None: return None
            s = 1 if m % 2 == 0 else -1
            L.append([s * p[0] - g.qc[h] * B.q[1], s * p[1], s * p[2]])
        t = R.terms(g, n)                                      # virtual cuts of the struck line: [GE.E30s], as in b99_label_scan
        return R.value(t.struck() if o == 'struck' and c != 'R' else t, L, B.q, None, 'minus')
    for o in ('struck', 'vertex', 'rung'):
        off = []; ref = None; worst = 0.0; num = skipped = 0; keys = set()
        for t in range(60):
            vp = list(range(5)); hp = list(range(12))
            if t: rng.shuffle(vp); rng.shuffle(hp)
            out = []
            for c, sd in R.CUTS[o].items():
                g = R.graph(o, [bool(x) for x in sd], hp, vp)
                keys.add(tuple(sorted((g.names[x] // 2 * 2, abs(g.qc[x])) for x in g.chords)))
                for n in ('G',) + O.REG[o]:
                    pr = random.Random(11)
                    for _ in range(6):
                        leg = [B.K.km, *B.K.kT]; glu = [pr.uniform(-20, 20), pr.uniform(-2, 2), pr.uniform(-2, 2)]
                        out.append(at(g, c, n, leg, glu))
            if ref is None: ref = out
            for i, (a, b) in enumerate(zip(ref, out)):
                if a is None or b is None: skipped += 1; continue
                scale = max(abs(x) for x in ref[i // 6 * 6:i // 6 * 6 + 6] if x is not None)      # the six points of one cut and term
                num += 1; d = abs(a - b) / max(scale, 1e-300) if a != b else 0.0
                if d > 1e-6: off.append((d, a, b))
                worst = max(worst, d)
        print(f'{o:6s} (chord line, q on it) {sorted(keys)}: {num} values compared, not mapped {skipped}, largest difference / term size {worst:.1e}; above 1e-6: {len(off)}', off[:2], flush=True)
        if old: continue
        npt, fl = B.scan(o, ('G',) + O.REG[o], [0, 1, 2, 3, 4]); bad += len(fl)
        ctl = '' if o == 'rung' else '; control (real cut alone) flagged %d' % len(B.scan(o, ('G',) + O.REG[o], [0, 1, 2, 3, 4], ['R'])[1])
        print(f'       infrared scan: {npt} directions, flagged {len(fl)}{ctl}', flush=True)
    print('total flagged', bad)

if __name__ == '__main__':
    if '--scan' in sys.argv:
        scan('--old' in sys.argv)
    else: main(int(next((a for a in sys.argv[1:] if a.isdigit()), 200)))
