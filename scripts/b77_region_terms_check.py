"""B77 tests T4-T7 (R.15c.1): region terms of the order-g target-gluon graphs, and T3 in the variables of B99
(outer minus and transverse momenta, inner plus momentum). Usage: python3 b77_region_terms_check.py [t4|t5|t6|t7] ..."""
(outer minus and transverse momenta, inner plus momentum). Usage: python3 b77_region_terms_check.py t4 | t5 | t6 | t7 GRID (t7: a few minutes)."""
import sys,numpy as np
a,b=0.299966,666.742          # q=(-a,b,0): x=0.3, Q^2=400, P+=1, m=1
def T4():
    I2=np.eye(2);Z=np.zeros((2,2));s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
    g=[np.block([[I2,Z],[Z,-I2]]).astype(complex)]+[np.block([[Z,t],[-t,Z]]) for t in s]; m=np.diag([1,-1,-1,-1])
    C=lambda p,n,t:np.array([(p+n)/2**.5,t[0],t[1],(p-n)/2**.5]); sl=lambda v:sum(m[i,i]*v[i]*g[i] for i in range(4)); d=lambda u,v:u@m@v
    q=C(-a,b,(0,0)); kh=C(a,0,(0,0)); K=kh+q; N=np.linalg.norm
    print("T4 region {T}, hard factor x K-gluon 1/g+ (b=%.0f)"%b)
    for gp in (.1,-1e-3,1e-6):
        gh=C(gp,0,(0,0)); D=K-gh; D2=d(D,D)
        I=sl(kh)@sl(gh); F=sl(K)@sl(gh)@sl(D)
        for eta in (1e-2,1e-8):
            lhs=F/(D2+1j*eta)/gp; rhs=sl(K)*2*b/(-2*b*gp+1j*eta)
            print("  g+=%8.0e eta=%.0e  gluon before photon |k^ g^|=%.1e ; after photon: |lhs-rhs|/|rhs|=%.1e  D^2/(-2bg+)=%.6f"%(gp,eta,N(I),N(lhs-rhs)/N(rhs),D2/(-2*b*gp)))
def T5():
    print("T5 region {T,qqg}: abs. integral, k^=(a,k-,kT), s=2a k- - kT^2<=0, right quark w=a-g+ -> 0")
    y=(np.arange(1500)+.5)/1500*400; w=np.exp(-y)*a; wj=w*400/1500; L=-np.log(1e-160); t=np.exp(-(np.arange(2400)+.5)/2400*L); tj=t*L/2400
    with np.errstate(all='ignore'):
        lt=np.log(t)[:,None]; W=w[None,:]
        wit=np.exp(np.clip(lt+1/W,-700,0)); pg=np.minimum(1,np.exp(.5*lt)/np.maximum(W,1e-90)**3)
    for e in (8,16,32,64,128):
        eta=10.**-e; ker=(tj/np.sqrt(t*t+eta*eta))[:,None]/(2*a)
        print("  eta=1e-%-4d none %9.3f  witness e^{1/w} %8.4f  (PG) %8.4f  (PG)w^-.7 %9.4f"%(e,*(np.sum(ker*A*(w**(ew-1)*wj)[None,:]) for A,ew in ((np.ones((2400,1500)),1),(wit,1),(pg,1),(pg,.3)))))
def cells(f,y,num):     # exact int f(y)/(alpha*y+beta) , f piecewise linear, y common grid; num=(alpha,beta) complex beta
    al,be=num; z=-be/al; d=y-z[:,None]; f0,f1=f[:,:-1],f[:,1:]; h=np.diff(y); sl=(f1-f0)/h
    return np.sum(sl*h+(f0-sl*d[:,:-1])*np.log(d[:,1:]/d[:,:-1]),axis=1)/al
def T6():
    print("T6 region {T}, gluon after photon: outer abs. integral of int dg+ amp*2b/(-2b g+ + i eta), k^+=a; outer (k-,kT,g-,gT)")
    pos=np.geomspace(1e-14,1.,1500); y=np.concatenate([-pos[::-1],[0],pos]); rng=np.random.default_rng(1); n=1500
    km,gm=rng.standard_cauchy((2,n))*2; kt=rng.normal(size=(n,2)); gt=rng.normal(size=(n,2)); wt=np.pi**2*4*(1+(km/2)**2)*(1+(gm/2)**2)/np.exp(-(kt**2).sum(1)/2-(gt**2).sum(1)/2)*(2*np.pi)**2
    k2=2*a*km-(kt**2).sum(1); w=a-y; g2=2*y*gm[:,None]-(gt**2).sum(1)[:,None]; kp2=2*w*(km-gm)[:,None]-((kt-gt)**2).sum(1)[:,None]
    base=(k2<0)[:,None]*np.exp(-np.sqrt(1+k2*k2)[:,None]-np.sqrt(1+g2**2)-np.sqrt(1+kp2**2)-(gt**2).sum(1)[:,None]-(kt**2).sum(1)[:,None])*(abs(w)<1)
    for nm,A in (("smooth",base),("cusp |g+|^.3",base*(1+np.abs(y)**.3)),("w^-.7",base*np.maximum(abs(w),1e-6)**-.7),("jump at g+=0 (excluded by H3)",base*(y>0))):
        r=[]
        for eta in (1e-1,1e-4,1e-7,1e-10):
            v=np.abs(cells(A,y,(np.full(n,-2*b),np.full(n,1j*eta))))*2*b*wt; r.append("%7.3f+-%.2f"%(v.mean(),v.std()/n**.5))
        print("  %-30s eta=1e-1,-4,-7,-10:"%nm,*r)
def T7(n=1.):
    print("T7 exact term, gluon after photon, INNER g+ : D=2(K+-g+)(K- -g-)-rho^2, outer abs. integral, n=%.1f"%n)
    r=1.;Km=b-.2;Kp=r*r/2/Km;u=a+Kp;kmn=-.2; Y=np.concatenate([-np.geomspace(1e-7,120,int(200*n))[::-1],np.geomspace(1e-7,120,int(200*n))])
    gmO=np.unique(np.concatenate([Y,Km+Y*1.0])); lr=np.linspace(np.log(1e-3),np.log(3.5),int(24*n)+1); rm=np.exp((lr[1:]+lr[:-1])/2); rw=rm**2*np.diff(lr)
    gl=gmO[:-1]*.55+gmO[1:]*.45; dg=np.diff(gmO); dg=np.where(dg>50,0,dg); nth=4
    fine=np.geomspace(1e-9,1.4,int(500*n)); y=np.unique(np.concatenate([Kp-fine,Kp+fine,u-fine,u+fine])); y=y[(abs(y)<1)&(abs(u-y)<1)]; w=u-y
    for nm in ("smooth","w^-.7"):
        out=[]
        for eta in (1e-3,1e-6,1e-9):
            tot=0.
            for ro,wro in zip(rm,rw):
                for th in (np.arange(nth)+.5)*np.pi/nth:
                    gT2=(r-ro*np.cos(th))**2+(ro*np.sin(th))**2
                    f=np.exp(-.5*np.sqrt(1+(2*y*gl[:,None]-gT2)**2)-.5*np.sqrt(1+(2*w*(kmn-gl)[:,None]-ro**2)**2)-gT2/2-ro**2/2)
                    if nm!="smooth": f=f*np.maximum(abs(w),1e-9)**-.7
                    al=-2*(Km-gl); be=2*Kp*(Km-gl)-ro**2+1j*eta
                    tot+=np.sum(np.abs(cells(f,y,(al,be)))*dg)*wro*2*np.pi/nth
            out.append("%9.4f"%(tot*Km))
        print("  %-7s eta=1e-3,-6,-9:"%nm,*out)
arg=sys.argv[1:]
if 't4' in arg: T4()
if 't5' in arg: T5()
if 't6' in arg: T6()
if 't7' in arg: T7(float(arg[1]) if len(arg)>1 else 1.)
