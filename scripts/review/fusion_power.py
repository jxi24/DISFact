"""Review B: is a single DIS fusion graph (gamma* g* -> q qbar) leading power when g* comes from a
target QUARK (pure singlet, k=4)?  -g projection of the photon, d=4, massless quarks.
Fixed collinear k (k_T, xi fixed), Q -> inf.  h = hard angle fixed; c = collinear qbar: kappa_T fixed."""
import numpy as np
s0=np.eye(2);sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]).astype(complex)
g=[np.kron(sx,s0)]+[np.kron(1j*sy,s) for s in(sx,sy,sz)]
g=[g[0]]+[x for x in g[1:]];met=np.diag([1.,-1,-1,-1])
sl=lambda p:sum(met[i,i]*p[i]*g[i] for i in range(4));dot=lambda a,b:a@met@b
for i in range(4):
    for j in range(4): assert np.allclose(g[i]@g[j]+g[j]@g[i],2*met[i,j]*np.eye(4))
def vec(p,m,x,y): return np.array([(p+m)/2**.5,x,y,(p-m)/2**.5])   # light-cone components, target along +
tr=np.trace
def run(Q,mode,x=.2,xi=.5,ang=(1.1,.7)):
    # Breit-like frame: P+ = Q ; target quark p massless collinear with p_T=0
    pp=.8*Q; p=vec(pp,0,0,0); kT=np.array([.6,.3]); kp=xi*Q
    pf=vec(pp-kp,(kT@kT)/(2*(pp-kp)),-kT[0],-kT[1]); k=p-pf
    q=vec(-x*Q,Q*Q/(2*x*Q),0,0); 
    W=k+q; s=dot(W,W)
    # qbar momentum r: r+ = y*(W+) ... solve on-shell pair
    if mode=='h':
        th,ph=ang
        n=np.array([np.sin(th)*np.cos(ph),np.sin(th)*np.sin(ph),np.cos(th)]); E=s**.5/2
        r0=np.concatenate([[E],E*n]); b=W/s**.5; gam=b[0]; bv=b[1:]
        r=np.empty(4); r[0]=gam*r0[0]+bv@r0[1:]; r[1:]=r0[1:]+bv*(r0[0]+ (bv@r0[1:])/(1+gam))
    else:
        # collinear to target: r_T fixed, r+ large; solve (W-r)^2=0
        rT=np.array([.5,-.4]); Wp=(W[0]+W[3])/2**.5; Wm=(W[0]-W[3])/2**.5
        f=lambda rp:dot(W-vec(rp,rT@rT/(2*rp),*rT),W-vec(rp,rT@rT/(2*rp),*rT))
        lo,hi=.5*Wp,1.5*Wp
        for _ in range(200):
            mid=(lo+hi)/2
            if f(lo)*f(mid)<=0: hi=mid
            else: lo=mid
        r=vec(lo,rT@rT/(2*lo),*rT)
    l=W-r; assert abs(dot(l,l))<1e-6*Q*Q and abs(dot(r,r))<1e-6*Q*Q
    a1=k-r; a2=l-k            # quark into photon; quark after photon before absorbing gluon
    A=lambda n_:[[g[m]@sl(a1)@g[n_]/dot(a1,a1), g[n_]@sl(a2)@g[m]/dot(a2,a2)] for m in range(4)]
    M=[A(n_) for n_ in range(4)]
    bar=lambda X:g[0]@X.conj().T@g[0]
    Lt=np.array([[tr(sl(pf)@g[m]@sl(p)@g[n]).real for n in range(4)] for m in range(4)])/dot(k,k)**2
    T=np.zeros((2,2))
    for m in range(4):
        for n in range(4):
            for n2 in range(4):
                w=-met[m,m]*met[n,n]*met[n2,n2]*Lt[n,n2]
                if abs(w)<1e-300: continue
                for i in range(2):
                    for j in range(2): T[i,j]+=(w*tr(sl(l)@M[n][m][i]@sl(r)@bar(M[n2][m][j]))).real
    return T,Lt
for mode,tx in(('h','{T,x,y}: hard fusion, fixed angle; power counting: leading = Q^0'),('c','spectator qbar collinear; leading = Q^2')):
    print('\n',tx); print('  Q      11            12+21         22            sum')
    for Q in(1e1,1e2,1e3,1e4):
        T,_=run(Q,mode); n=1 if mode=='h' else Q**2
        T=T/n
        print(f'  {Q:.0e} {T[0,0]:13.5g} {T[0,1]+T[1,0]:13.5g} {T[1,1]:13.5g} {T.sum():13.5g}')
print('\nPhysical gluon tensor of the target quark, gauge invariant M~ against plain transverse M (diagonal sums)')
for Q in(1e2,1e4):
    _,Lt=run(Q,'c'); n=np.array([1,0,0,1])/2**.5
    kT=np.array([.6,.3]);kp=.5*Q
    plus=lambda T:(T[0]+T[3])/2**.5
    Mpj=[(Lt[0,j]+Lt[3,j])/2**.5 for j in(1,2)]
    Mpp=(Lt[0,0]+Lt[0,3]+Lt[3,0]+Lt[3,3])/2
    plain=Lt[1,1]+Lt[2,2]; til=sum(Lt[j,j]-2*kT[j-1]*Mpj[j-1]/kp+kT[j-1]**2*Mpp/kp**2 for j in(1,2))
    print(f'  Q={Q:.0e}  sum_j M^jj = {plain:.6g}   sum_j M~^jj = {til:.6g}   ratio {til/plain:.4g}')
print('\nHard region, phi average, Q=1e3: graph 11, sum')
for th in(.5,1.1,1.6,2.1,2.6):
    v=[run(1e3,'h',ang=(th,2*np.pi*i/8))[0] for i in range(8)]
    print(f'  theta={th}: 11 = {np.mean([t[0,0] for t in v]):.4g}, sum = {np.mean([t.sum() for t in v]):.4g}')
