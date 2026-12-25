"""B77 tests T1, T2 (R.15c.1): order-g target-gluon graph, left quark k (=total), right quark k'=k-g, right gluon g.
Units m=1, P+=1, P-=M2/2. LC metric a.b=a+b-+a-b+-aT.bT. Pure python + numpy."""
import numpy as np
M2=0.5; x=0.3; Q2=400.
Pp,Pm=1.,M2/2
# q=(-a,b,0), 2ab=Q2, P.q=b-a*Pm=Q2/(2x)
b=(Q2/(2*x)+np.sqrt((Q2/(2*x))**2+2*Q2*Pm))/2; a=Q2/(2*b)
print("x_N=a=%.6f b=%.3f"%(a,b))
# ---------- T1: spin numerator at the pole k^2=0,(k+q)^2=0
I2=np.eye(2);Z=np.zeros((2,2));s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
g=[np.block([[I2,Z],[Z,-I2]]).astype(complex)]+[np.block([[Z,t],[-t,Z]]) for t in s]; eta4=np.diag([1,-1,-1,-1])
def cart(p,m,t): return np.array([(p+m)/2**.5,t[0],t[1],(p-m)/2**.5])
def dot(u,v): return u@eta4@v
def sl(v): return sum(eta4[i,i]*v[i]*g[i] for i in range(4))
P=cart(Pp,Pm,(0,0)); q=cart(-a,b,(0,0))
def upole(r): # k^2=0 on the cut: a r^2/(u-a)=2ub
    return (a+np.sqrt(a*a+2*a*r*r/b))/2
def split(u,r):
    km=r*r/(2*(u-a))-b; k=cart(u,km,(r,0)); K=k+q
    Pt=P-q*dot(P,q)/dot(q,q); Pt2=dot(Pt,Pt)
    U=g[0]@sl(k)@sl(K); B=g[0]@sl(k)@sl(P)@sl(K)@sl(P)/Pt2
    return k,K,U,B
print("\nT1 pole numerator N_d=U+B/(d-2) seen through functional L that kills N_4")
for r in (.5,1.,2.):
    u=upole(r);k,K,U,B=split(u,r); N4=U+B/2
    Lm=B-N4*np.vdot(N4,B)/np.vdot(N4,N4); L=lambda X:np.vdot(Lm,X)/np.linalg.norm(Lm)
    n=lambda d:abs(L(U+B/(d-2)))/np.linalg.norm(U)
    print(" r=%.1f u-a=%.2e k2=%.1e K2=%.1e |L N_d|/|U|: d=4 %.1e  d=3.9 %.2e d=3.8 %.2e"%(r,u-a,dot(k,k),dot(K,K),n(4),n(3.9),n(3.8)))
# ---------- T2: pole next to target, s=k^2<=0 (spacelike), w=k'+ -> 0, integrate u (via t=-s), w, r
# measure du/(2(u-a)); at fixed r t=-s=2ub-a r^2/(u-a), increasing in u
def T2(psi,eta,etaw=1.,nt=400,nw=1200,tmin=1e-300):
    y=(np.arange(nw)+.5)/nw*400.; w=np.exp(-y); wj=w*400./nw       # w in (0,1)
    L0=np.log(1e-160); tt=np.exp(L0+(np.arange(nt*4)+.5)/(nt*4)*(-L0)); tj=tt*(-L0)/(nt*4)
    tot=0
    for r in np.linspace(.6,2,8):
        # solve 2ub(u-a)-t(u-a)-a r^2=0
        B_=-(2*a*b+tt); C_=a*tt-a*r*r; u=(-B_+np.sqrt(B_*B_-8*b*C_))/(4*b)
        jac=1/(2*b+a*r*r/(u-a)**2)/(2*(u-a))
        A=psi(tt[:,None],w[None,:])
        tot+=r*np.exp(-r*r)*np.sum((tj*jac*tt/(tt**2+eta**2))[:,None]*A*(w**(etaw-1)*wj*np.exp(-w))[None,:])
    return tot*b
rho=lambda z:np.clip(z,0,1)
with np.errstate(over='ignore'):
    exp_=lambda t,w:np.where(np.log(t)+1/w>0,1.,np.exp(np.maximum(np.log(t)+1/w,-700)))
    pow_=lambda t,w:np.minimum(1,t**.5/np.maximum(w,1e-100)**3)
    none=lambda t,w:np.ones(np.broadcast(t,w).shape)
    print("\nT2 pole next to target: integral vs regulator eta")
    print("  eta    no vanishing   exp growth   power M=3,al=.5   same,w^(-.7)")
    for e in (4,8,16,32,64,128):
        print("  1e-%-4d"%e,*("%12.4f"%T2(p,10.**-e,ew) for p,ew in ((none,1),(exp_,1),(pow_,1),(pow_,.3))))
