#!/usr/bin/env python3
"""B106: do the solve loops [GE.E14g] give an invertible cut matrix in every labelling?  Paper-side check, no Lean is run.
Run: python3 -B scripts/b106_solve_loops.py.  Kept graphs k <= 2 (DIS, quark and gluon PDF; routing [GE.7] of main), 80 random labellings each.
greedy: the rule before B106 (A), [GE.E14g5]; new: the rule of B106 (A).  For the graphs where greedy fails: the data on which the value of the
graph can depend through the choice of the solve loops, collected over the labellings."""
import sys,random
import p4_k2_classify as M
import numpy as np
from collections import Counter
from b99_lean_rules import pick_solve
M.FULL_BLOB=True; rng=random.Random(3)
def det(rows,l):
    if not rows: return 1. if not l else 0.
    return abs(np.linalg.det(np.array([[r[j] for j in l] for r in rows],float))) if len(l)==len(rows) else 0.
def solve(L,r):
    """(rows, greedy list, new list, cut lines independent, coordinate loops of cut lines, loops through the target)"""
    vp,vtx,fld,pair,kinds,sides=L; chords,lc,qc,iscut,tgt=r; n=len(chords)
    ek=[j for j in range(n) if fld[chords[j]]=='e' and iscut(chords[j])]; reps=[h for h in range(len(vtx)) if iscut(h) and sides[vtx[h]] and fld[h]!='e']
    co=lambda h: next((j for j in range(n) if lc[h][j] and j not in ek and chords[j] in(h,pair[h])),None)
    tk=[co(h) for h in reps if co(h) is not None]; acc=[]
    for h in reps:
        j=co(h)
        if j is None: j=next((j for j in range(n) if lc[h][j] and j not in ek and j not in acc and j not in tk),None)
        if j is not None and j not in acc: acc.append(j)
    rows=[lc[h] for h in reps]; loops=[j for j in range(n) if j not in ek]
    indep=not reps or np.linalg.matrix_rank(np.array(rows)[:,loops])==len(reps) if loops or not reps else False
    tl=[j for j in range(n) if any(kinds[vtx[h]]==M.T and lc[h][j] for h in range(len(vtx)))]
    return rows,acc,pick_solve(rows,loops,acc),bool(indep),tk,tl,ek,n
for k in(0,1,2):
  for name in('dis','q0','g'):
    gs=[g for g in M.enumerate_graphs(k,name=='dis',None if name=='dis' else name).values() if not M.leg_correction(g)]
    bad=[]; cnt=Counter()
    for g in gs:
        S={v for A in M.regions(g) for v in A} if name=='dis' else set(); c=Counter(); data=set()
        for _ in range(80):
            L=M.labelled(g,rng); rows,gr,nw,ind,tk,tl,ek,n=solve(L,M.route(L,{L[0][v] for v in S},True))
            og,on=det(rows,gr)>.5,det(rows,nw)>.5
            if og: assert nw==gr
            assert not set(nw)&set(ek)
            if on: assert set(tk)<=set(nw)          # coordinate loops of cut lines are always solve loops
            c['greedy fails' if ind and not og else 'dependent' if not ind else 'ok']+=1
            if ind and not on: c['new fails']+=1
            free=[j for j in range(n) if j not in nw and j not in ek]
            data.add((round(det(rows,nw)),len(free),sum(j in tl for j in free)))
        if c['greedy fails']: bad.append((g,c,data))
        cnt['new fails']+=bool(c['new fails']); cnt['dependent in some labellings only']+=0<c['dependent']<80
        cnt['value data depend on labelling']+=len(data)>1 and not c['dependent']
    scope=[b for b in bad if name=='dis' and M.dis_chain(b[0]) and not M.wall_zero(b[0])]
    print(k,name,len(gs),'graphs; greedy fails for some labelling:',len(bad),'(in scope, not zero by support/colour: %d);'%len(scope),dict(cnt))
    print('     where greedy fails: sets of (|det A|, free loops, of these through the target):',Counter(str(sorted(b[2])) for b in bad)) if bad else None
    for g,c,d in scope: print('      ',M.show(g)[0],dict(c),sorted(d),'regions',len(M.regions(g)))
