"""B32: brute-force check of P4.d1.2 hypotheses over DIS graphs with gPower <= 2 (nf = 2).

Enumerates every IsDIS cut graph (incl. B32 (d) target_cut and (e) photon_reach) with at most two
inner vertices, all regions, and checks: no region, or a top region with collinearOrder 0 and h1
([P4.d1.17]). Also counts graphs where {T} is a region and h1 fails (relevant for option (c)).
B32 (g) (project lead, 2026-12-07): [RG.5] requires that on each side of the cut the target has at
most one quark-like leg and no ghost leg; graphs failing it have no region. Expected: 0 failures
and `{T}` is a region with h1 whenever a region exists.
Run: python3 scripts/b32_region_enum.py   (about a minute)
"""
import itertools, sys
NF=2
def dual(f):
    k=f[0]
    return {'q':('a',f[1]),'a':('q',f[1]),'g':('g',),'c':('cb',),'cb':('c',)}[k] if k in('q','a') else {'g':('g',),'c':('cb',),'cb':('c',)}[k]
def sig(kind):
    n=kind[0]
    if n in('qqg',): return [('q',kind[1]),('a',kind[1]),('g',)]
    if n=='ggg': return [('g',)]*3
    if n=='gggg': return [('g',)]*4
    if n=='ghost': return [('c',),('cb',),('g',)]
    if n in('cur','ctcur','ctq'): return [('q',kind[1]),('a',kind[1])]
    if n=='ctg': return [('g',)]*2
    if n=='ctgh': return [('c',),('cb',)]
gp={'qqg':1,'ggg':1,'ghost':1,'gggg':2,'ctq':2,'ctg':2,'ctgh':2,'cur':0,'ctcur':2}
quarklike=lambda f:f[0] in('q','a'); parton=lambda f:f[0] in('q','a','g')
inner1=[('qqg',f) for f in range(NF)]+[('ggg',),('ghost',)]
inner2=[('gggg',),('ctq',0),('ctq',1),('ctg',),('ctgh',)]
def matchings(hs):
    # hs list of indices; yield dict pairing or 't'
    if not hs: yield {}; return
    h=hs[0]; rest=hs[1:]
    for m in matchings(rest):
        m2=dict(m); m2[h]='t'; yield m2
    for i,h2 in enumerate(rest):
        if FIELD[h2]==dual(FIELD[h]):
            r2=rest[:i]+rest[i+1:]
            for m in matchings(r2):
                m2=dict(m); m2[h]=h2; m2[h2]=h; yield m2
stats=dict(graphs=0,withregion=0,toptgt=0,fail=0,tregion=0,tregion_noh1=0,tregion_h1=0)
fails=[]
def check(kinds,sides):
    global FIELD
    V=len(kinds)  # vertex 0 = t
    hes=[]; 
    for v in range(1,V):
        for f in sig(kinds[v]): hes.append((v,f))
    FIELD=[f for v,f in hes]
    VT=[v for v,f in hes]
    for m in matchings(list(range(len(hes)))):
        # edges: list of (u,w,field_at_u,field_at_w)
        edges=[]
        for h,o in m.items():
            if o=='t': edges.append((VT[h],0,FIELD[h],dual(FIELD[h])))
            elif h<o: edges.append((VT[h],VT[o],FIELD[h],FIELD[o]))
        adj={v:set() for v in range(V)}
        for u,w,_,_ in edges: adj[u].add(w); adj[w].add(u)
        def comp(start,allowed):
            seen={start}; st=[start]
            while st:
                x=st.pop()
                for y in adj[x]:
                    if y in allowed and y not in seen: seen.add(y); st.append(y)
            return seen
        if len(comp(0,set(range(V))))!=V: continue
        tl=[w for u,w,_,_ in edges if w==0]
        tends=[u for u,w,_,_ in edges if w==0]
        if not all(any(sides[u]==s for u in tends) for s in (True,False)): continue
        nont=set(range(1,V))
        ok=True
        for v in nont:
            if not ({1,2}&comp(v,nont)): ok=False;break
        if not ok: continue
        stats['graphs']+=1
        # half-edges with A-end: represent each edge twice
        darts=[]
        for u,w,fu,fw in edges: darts.append((u,w,fu)); darts.append((w,u,fw))
        def iscut(a,b): return kinds[a][0]!='t' and kinds[b][0]!='t' and sides[a]!=sides[b]
        regions=[]
        tgt_ok=all(sum(quarklike(fw) for u,w,fu,fw in edges if w==0 and sides[u]==s)<=1 for s in (True,False)) \
            and not any(fw[0] in ('c','cb') for u,w,fu,fw in edges if w==0)
        innerv=list(range(3,V))
        for r in range(len(innerv)+1):
            for sub in itertools.combinations(innerv,r):
                A={0,*sub}; H=set(range(V))-A
                if any(comp(x,A)!=A for x in A): continue
                if any(comp(x,H)!=H for x in H): continue
                good=True; att={}
                for s in (True,False):
                    at=[(a,b,f) for a,b,f in darts if a in A and b not in A and sides[b]==s]
                    att[s]=at
                    if not at or not all(parton(f) for _,_,f in at) or sum(quarklike(f) for _,_,f in at)>1 or any(quarklike(f) and iscut(a,b) for a,b,f in at): good=False
                if good and tgt_ok: regions.append((A,att))
        if not regions: continue
        stats['withregion']+=1
        for A,att in regions:
            if A=={0}:
                stats['tregion']+=1
                h1=any(quarklike(f) for s in (True,False) for _,_,f in att[s]) or all(sum(1 for a,b,f in att[s] if f==('g',) and not iscut(a,b))==1 for s in (True,False))
                if not h1: stats['tregion_noh1']+=1
        if any(A=={0} and (any(quarklike(f) for s in (True,False) for _,_,f in att[s]) or all(sum(1 for a,b,f in att[s] if f==('g',) and not iscut(a,b))==1 for s in (True,False))) for A,att in regions):
            stats['tregion_h1']+=1
        tops=[(A,att) for A,att in regions if all(A<=B for B,_ in regions)]
        okc=False
        for A,att in tops:
            order=sum(gp[kinds[v][0]] for v in A if v!=0)//2
            h1=any(quarklike(f) for s in (True,False) for _,_,f in att[s]) or all(sum(1 for a,b,f in att[s] if f==('g',) and not iscut(a,b))==1 for s in (True,False))
            if order==0 and h1: okc=True
            if A=={0} and h1: stats['toptgt']+=1
        if not okc:
            stats['fail']+=1
            if len(fails)<1: fails.append(([k[0] for k in kinds[3:]],sides[3:],[(u,w,fu[0]) for u,w,fu,fw in edges],[sorted(A) for A,_ in regions],len(tops)))
for pk in [('cur',0),('cur',1),('ctcur',0)]:
  for pk2 in [('cur',0),('cur',1),('ctcur',0),('ctcur',1)]:
    pg=gp[pk[0]]+gp[pk2[0]]
    for inn in ([[]] + [[x] for x in inner1+inner2] + [list(c) for c in itertools.combinations_with_replacement(inner1,2)]):
        if pg+sum(gp[x[0]] for x in inn)>2: continue
        kinds=[('t',),pk,pk2]+inn
        for sd in itertools.product([True,False],repeat=len(inn)):
            check(kinds,[True,True,False]+list(sd))
print(stats)
if stats['tregion_h1']==stats['withregion']: print("{T} region with h1 whenever a region exists")
for f in fails: print(f)

