#!/usr/bin/env python3
"""B99 (A): infrared corner scan of the new evaluator for different labellings (chord = gluon or a loop quark).
Run: python3 -B scripts/b99_label_scan.py.  Uses the transliteration b99_lean_rules.py, mode "minus"; no Lean is run.
The second loop coordinate is p0 + c lam^a (minus) and v0 + lam^b e (transverse); the weight lam^(a+2b) |sum over cuts and
region terms| must fall as lam -> 0: flagged if both local slopes are < 0.2, as in b99_options_check.py.  lam >= 1e-2, so that
l_T^2 >= 1e-8 is resolved in double precision.  Control: the real cut alone must be flagged.  No uvSub: its terms are at most 1/|l_T| at these points.  UV corners are not scanned."""
import itertools, math
import numpy as np
import b99_options_check as O
import b99_lean_rules as R

K = O.Kin(); q = [float(x) for x in K.q]; E = (0.6, 0.8)
def total(o, names, vp, l2, cuts=None):
    tot = 0.0; big = 0.0
    for c in cuts or R.CUTS[o]:
        g = R.graph(o, [bool(x) for x in R.CUTS[o][c]], None, vp)
        for n in names:
            t = R.terms(g, n); half = 1.0
            if o == "struck" and c != "R": t = t.struck(); half = 0.5
            leg = [j for j, h in enumerate(g.chords) if g.names[h] in (0, 1, 8, 9)][0]; h = g.names[g.chords[leg]]
            s = 1 if h % 2 == 0 else -1; L = [None, None]; L[leg] = [s * K.km, s * K.kT[0], s * K.kT[1]]; L[1 - leg] = l2
            x = half * O.SGN[n] * R.value(t, L, q, None, "minus").real; tot += x; big = max(big, abs(x))
    return tot, big

LAM = (1e-1, 10 ** -1.5, 1e-2)
def scan(o, names, vp, cuts=None):
    flagged = []; npt = 0; pts = {0.0}
    for a in (K.km, K.Km, q[1]): pts |= {a, -a}
    for p0 in sorted(pts):
        for sg in (0, 1, -1):
            for a, b, c in itertools.product((0.5, 1, 2), (0.5, 1, 2), (0.7, -0.7)):
                w = []; rel = 1.0
                for lam in LAM:
                    r = lam ** b; x, m = total(o, names, vp, [p0 + c * lam ** a, sg * K.kT[0] + r * E[0], sg * K.kT[1] + r * E[1]], cuts)
                    w.append(abs(x) * lam ** (a + 2 * b)); rel = abs(x) / (m + 1e-300)
                npt += 1
                if rel < 1e-7 or w[2] < 1e-9: continue                      # rounding level (1e-16/l_T^2), or negligible
                s1, s2 = (math.log10(max(w[i], 1e-300) / w[i + 1]) / 0.5 if w[i + 1] else 9.0 for i in (0, 1))
                if s1 < 0.2 and s2 < 0.2: flagged.append((round(p0, 3), sg, a, b, c, [f"{y:.1e}" for y in w]))
    return npt, flagged

if __name__ == "__main__":
    bad = 0; seen = set()
    for o in ("struck", "vertex", "rung"):
        for vp4 in itertools.permutations(range(4)):
            vp = list(vp4) + [4]; g = R.graph(o, [bool(x) for x in R.CUTS[o]["R"]], None, vp)
            key = (tuple(g.names[c] for c in g.chords), tuple(g.qc[c] for c in g.chords))
            if (o, key) in seen: continue
            seen.add((o, key)); npt, fl = scan(o, ("G",) + O.REG[o], vp); bad += len(fl)
            print(f"{o:6s} chords {key[0]} q on chords {key[1]}: {npt} directions, flagged {len(fl)} {fl[:3]}", flush=True)
            if o != "rung": print(f"       control, real cut alone: flagged {len(scan(o, ('G',) + O.REG[o], vp, ['R'])[1])}", flush=True)
    print("total flagged", bad)
