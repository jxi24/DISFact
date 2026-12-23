#!/usr/bin/env python3
"""B106: does the greedy solve-loop choice [GE.E14g] find one loop per cut line in every labelling?  Paper-side check, no Lean is run.
Run: python3 -B scripts/b106_solve_loops.py.  Kept graphs k <= 2 (DIS with the new and the old routing, quark PDF), 80 random labellings each.
Printed keys: (solve loops found and cut matrix invertible, cut lines linearly independent)."""
import sys,random
import p4_k2_classify as M
import numpy as np
from collections import Counter
M.FULL_BLOB=True; rng=random.Random(3)
def solve(L,r):
    vp,vtx,fld,pair,kinds,sides=L; chords,lc,qc,iscut,tgt=r; n=len(chords)
    ek=[j for j in range(n) if fld[chords[j]]=='e' and iscut(chords[j])]; reps=[h for h in range(len(vtx)) if iscut(h) and sides[vtx[h]] and fld[h]!='e']
    if not reps: return True,True
    if len(reps)>n-len(ek): return False,False
    co=lambda h: next((j for j in range(n) if lc[h][j] and j not in ek and chords[j] in(h,pair[h])),None)
    tk=[co(h) for h in reps if co(h) is not None]; acc=[]
    for h in reps:
        j=co(h)
        if j is None: j=next((j for j in range(n) if lc[h][j] and j not in ek and j not in acc and j not in tk),None)
        if j is not None and j not in acc: acc.append(j)
    A=[[lc[h][j] for j in acc] for h in reps]
    rank=np.linalg.matrix_rank(np.array([lc[h] for h in reps]).reshape(len(reps),n)[:,[j for j in range(n) if j not in ek]])
    good=len(acc)==len(reps) and abs(np.linalg.det(np.array(A,float)))>.5
    return good, bool(rank==len(reps))
for k in(0,1,2):
  for name,qf in(('dis',True),('dis',False),('q0',True)):
    gs=[g for g in M.enumerate_graphs(k,name=='dis',None if name=='dis' else name).values() if not M.leg_correction(g)]
    out=[]
    for g in gs:
        S={v for A in M.regions(g) for v in A} if name=='dis' else set(); c=Counter()
        for _ in range(80):
            L=M.labelled(g,rng);c[solve(L,M.route(L,{L[0][v] for v in S},qf))]+=1
        if any(not a and b for a,b in c): out.append((M.show(g)[0],dict(c),M.dis_chain(g) if name=='dis' else M.pdf_chain(g,name),M.wall_zero(g),len(M.regions(g)) if name=='dis' else '-'))
    print(k,name,'quark-first' if qf else 'old',len(gs),'solvable but greedy choice fails for some labelling:',len(out),'of these in scope, not zero by support/colour:',sum(bool(o[2]) and not o[3] for o in out))
    if qf:
        for o in out:
            if o[2] and not o[3]: print('    ',o)
