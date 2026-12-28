"""Review B: IsDIS / IsRegion clauses [G.20],[G.20c],[RG.5] on explicit graphs, and k<=2 enumeration
with / without target_one_quark. Vertex 0 = target."""
import itertools, sys
NF=2
def dual(f): return {'q':('a',)+f[1:],'a':('q',)+f[1:],'g':('g',),'c':('cb',),'cb':('c',)}[f[0]]
def subsets(s):
    s=list(s)
    for r in range(len(s)+1): yield from (set(c) for c in itertools.combinations(s,r))
class G:
    def __init__(s,kinds,sides,edges):   # edge (u,w,field at u)
        s.k,s.s,s.V=kinds,sides,len(kinds); s.e=edges
        s.d=[]                           # darts: (edge id, u, w, field at u)
        for i,(u,w,f) in enumerate(edges): s.d+= [(i,u,w,f),(i,w,u,dual(f))]
        s.ph={v for v in range(s.V) if kinds[v][0] in('cur','ctcur')}
    def cut(s,u,w): return s.k[u][0]!='t' and s.k[w][0]!='t' and s.s[u]!=s.s[w]
    def comp(s,v,ok,uncut=False):
        seen={v};st=[v]
        while st:
            x=st.pop()
            for _,a,b,_ in s.d:
                if a==x and b in ok and b not in seen and not(uncut and s.s[a]!=s.s[b]): seen.add(b);st.append(b)
        return seen
    def dis(s):
        bad=[];N=set(range(s.V));nt=N-{0}
        if s.comp(0,N)!=N: bad.append('connected')
        if {s.s[w] for _,u,w,_ in s.d if u==0}!={True,False}: bad.append('target_cut')
        if any(not(s.comp(v,nt)&s.ph) for v in nt): bad.append('photon_reach')
        if any(u==w for u,w,_ in s.e): bad.append('selfloop?') if any(u==w==0 for u,w,_ in s.e) else None
        for X in subsets(nt-s.ph):
            if not X or s.comp(min(X),X)!=X: continue
            if not any(u in X and w==0 for _,u,w,_ in s.d): continue
            if sum(u in X and w not in X and w!=0 for _,u,w,_ in s.d)<=1: bad.append('no_target_leg');break
        return bad
    def region(s,A):
        bad=set();H=set(range(s.V))-A;ql=lambda f:f[0] in 'qa'
        if s.comp(0,A)!=A: bad.add('A_connected')
        if s.comp(min(H),H)!=H: bad.add('H_connected')
        for sd in(True,False):
            at=[(u,w,f) for _,u,w,f in s.d if u in A and w in H and s.s[w]==sd]
            if not at: bad.add('attach_nonempty')
            if any(f[0] in('c','cb') for *_,f in at): bad.add('attach_parton')
            if sum(ql(f) for *_,f in at)>1: bad.add('attach_one_quark')
            if any(ql(f) and s.cut(u,w) for u,w,f in at): bad.add('attach_not_cut')
            tl=[f for _,u,w,f in s.d if u==0 and s.s[w]==sd]
            if sum(map(ql,tl))>1: bad.add('target_one_quark')
            if any(f[0] in('c','cb') for f in tl): bad.add('target_no_ghost')
        for i,u,w,f in s.d:
            if u in H and w in H and not s.cut(u,w):
                W={u};ch=True
                while ch:
                    ch=False
                    for j,a,b,_ in s.d:
                        if j!=i and a in W and b in H and b not in W: W.add(b);ch=True
                if w in W: continue
                if not(W&s.ph) and not any(a in W and b in A and s.cut(a,b) for _,a,b,_ in s.d): bad.add('no_target_selfEnergy')
        for v in H:
            if not s.comp(v,H,uncut=True)&s.ph: bad.add('H_photon')
        return bad
def show(name,g,want=None):
    print('\n##',name); print('  k =',sum(gp[k[0]] for k in g.k),' IsDIS violations:',g.dis() or 'none')
    inner=set(range(1,g.V))-g.ph
    regs=[(sorted({0}|S),g.region({0}|S)) for S in subsets(inner)]
    print('  regions:',[a for a,b in regs if not b] or 'NONE')
    for a,b in regs:
        if want is None or a in want: print('   A =',a,'fails:',sorted(b) or 'nothing')
gp={'t':0,'qqg':1,'ggg':1,'ghost':1,'gggg':2,'ctq':2,'ctg':2,'ctgh':2,'cur':0,'ctcur':2}
L,R=True,False;q=('q',0);a=('a',0);p=('q',1);g_=('g',)
if __name__=='__main__':
    Q=('qqg',0);P=('qqg',1);C=('cur',0)
    # field at u for a fermion line running u->w (row/orientation immaterial for the clauses): 'q' leaves u
    # 1. rescattering squared: active quark T-cL,cR-T; spectator T-x|y-T; gluons x-a (left struck), y-b (right)
    show('spectator rescattering on both sides, k=4',G([('t',),C,C,P,P,Q,Q],[L,L,R,L,R,L,R],
      [(0,1,q),(1,5,q),(5,6,q),(6,2,q),(2,0,q),(0,3,p),(3,4,p),(4,0,p),(3,5,g_),(4,6,g_)]),[[0],[0,3],[0,4],[0,3,4],[0,3,4,5]])
    # 2. pure singlet: target quark p: T-x|y-T, gluons x-a, y-b, loop of flavour 0
    ks=[('t',),C,C,P,P,Q,Q];sd=[L,L,R,L,R,L,R];base=[(0,3,p),(3,4,p),(4,0,p),(3,5,g_),(4,6,g_)]
    show('pure singlet 11: cL-a|b-cR|cL',G(ks,sd,base+[(1,5,q),(5,6,q),(6,2,q),(2,1,q)]))
    show('pure singlet 12: loop cL-a|cR-b|cL',G(ks,sd,base+[(1,5,q),(5,2,q),(2,6,q),(6,1,q)]))
    # enumeration k<=2 : does target_one_quark matter given NoTargetLegCorrection?
    sig={'qqg':lambda f:[('q',f),('a',f),g_],'ggg':lambda f:[g_]*3,'gggg':lambda f:[g_]*4,'ghost':lambda f:[('c',),('cb',),g_],
      'cur':lambda f:[('q',f),('a',f)],'ctg':lambda f:[g_]*2,'ctgh':lambda f:[('c',),('cb',)]}
    sig['ctcur']=sig['ctq']=sig['cur']
    def match(hs,F):
        if not hs: yield [];return
        h,*r=hs
        for m in match(r,F): yield [(h,None)]+m
        for i,x in enumerate(r):
            if F[x]==dual(F[h]):
                for m in match(r[:i]+r[i+1:],F): yield [(h,x)]+m
    i1=[('qqg',0),('qqg',1),('ggg',),('ghost',)];i2=[('gggg',),('ctq',0),('ctq',1),('ctg',),('ctgh',)]
    n=nd=nr=nq=0;diff=[]
    for c1 in[('cur',0),('cur',1),('ctcur',0)]:
      for c2 in[('cur',0),('cur',1),('ctcur',0),('ctcur',1)]:
        for inn in [[]]+[[x] for x in i1+i2]+[list(c) for c in itertools.combinations_with_replacement(i1,2)]:
          kinds=[('t',),c1,c2]+inn
          if sum(gp[k[0]] for k in kinds)>2: continue
          for ss in itertools.product([L,R],repeat=len(inn)):
            hv=[(v,f) for v in range(1,len(kinds)) for f in sig[kinds[v][0]](kinds[v][1] if len(kinds[v])>1 else 0)]
            for m in match(list(range(len(hv))),[f for _,f in hv]):
              gr=G(kinds,[L,L,R]+list(ss),[(hv[h][0],0 if x is None else hv[x][0],hv[h][1]) for h,x in m])
              n+=1
              if gr.dis(): continue
              nd+=1
              fl=[gr.region({0}|S) for S in subsets(set(range(3,len(kinds))))]
              nr+=any(not b for b in fl)
              if any(b=={'target_one_quark'} for b in fl): nq+=1;diff.append((kinds,ss,gr.e))
    print('\n## k<=2: pairings',n,'IsDIS',nd,'with region',nr,'; graphs where target_one_quark alone removes a region:',nq)
    for d in diff[:4]: print('  ',d)
