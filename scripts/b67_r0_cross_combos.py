"""B67 r = 0 cross-term check: V+S combinations of the defects (numpy, d = 4).
Normalization: Lambda_cov = i pi gamma^mu, Sigma_cov = -i pi p/; defects from b67_r0_cross_indep.py:
dSigma(p) = -i pi (kappa^2/p+ gamma^+ + kappa/_T), dLambda^-(k,k') = -i pi kappa^2/(k+ k'+) gamma^+.
"""
import numpy as np
s2=np.sqrt(2); I=1j
g0=np.diag([1,1,-1,-1]).astype(complex)
sx=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]])]
gk=lambda s: np.block([[np.zeros((2,2)),s],[-s,np.zeros((2,2))]]).astype(complex)
g1,g2,g3=[gk(s) for s in sx]; gp=(g0+g3)/s2; gm=(g0-g3)/s2
sl=lambda a: a[0]*gm+a[1]*gp-a[2]*g1-a[3]*g2
dot=lambda a,b: a[0]*b[1]+a[1]*b[0]-a[2]*b[2]-a[3]*b[3]
S=lambda p: sl(p)/dot(p,p)
pi=np.pi
def run(K,Km,Qp,Qm,kap,phi,w=1.0):
    k=np.array([K,Km,kap*np.cos(phi),kap*np.sin(phi)]); q=np.array([Qp,Qm,0,0]); kp=k+q
    kT=np.array([0,0,k[2],k[3]])
    dS=lambda p: -I*pi*(kap**2/p[0]*gp+sl(kT))
    dL=lambda a,b: -I*pi*kap**2/(a[0]*b[0])*gp
    wt=np.abs(Qp*dL(k,kp)-(dS(k)-dS(kp))).max()
    Hd=dL(kp,k)@S(kp)@gm+gm@S(kp)@dL(k,kp)+gm@S(kp)@dS(kp)@S(kp)@gm
    Hc=I*pi*gm@S(kp)@gm
    Y=dL(kp,k)+w*gm@S(k)@dS(k); Yc=I*pi*gm+w*gm@S(k)@(-I*pi*sl(k))
    res={'WT':wt}
    for nm,Phi in (('g-',gm),('k g- k',sl(k)@gm@sl(k)),('g+',gp)):
        res['hb '+nm]=(np.trace(Hd@Phi),np.trace(Hc@Phi))
        tr=lambda Yx: np.trace(sl(kp)@Yx@S(k)@Phi@S(k)@gm)
        res['cat '+nm]=(tr(Y),tr(Yc))
    return res
for kin in [(3.,-0.4,-1.,5.,0.5),(2.,0.3,-1.5,4.,1.2)]:
    print('kin',kin)
    r=run(*kin,phi=0.3); print(' WT residual',r['WT'])
    phis=np.linspace(0,2*np.pi,64,endpoint=False)
    for key in r:
        if key=='WT': continue
        a=np.mean([run(*kin,phi=p)[key][0] for p in phis]); c=np.mean([run(*kin,phi=p)[key][1] for p in phis])
        print(f' {key:10s} defect(phi=0.3)={r[key][0]:.5g} cov={r[key][1]:.5g} | phi-avg defect={a:.5g} cov={c:.5g}')
print('--- cat ears with both legs target legs: k1 -> k2 = k1 + q, q_T = 0')
def comps(M): return dict(gp=np.trace(gm@M)/4, gm=np.trace(gp@M)/4, g1=-np.trace(g1@M)/4, g2=-np.trace(g2@M)/4, one=np.trace(M)/4)
for kin in [(3.,-0.4,-1.,5.,0.5),(2.,0.3,-1.5,4.,1.2)]:
    K,Km,Qp,Qm,kap=kin; phi=0.3
    k1=np.array([K,Km,kap*np.cos(phi),kap*np.sin(phi)]); k2=k1+np.array([Qp,Qm,0,0]); kT=np.array([0,0,k1[2],k1[3]])
    dS=lambda p: -I*pi*(kap**2/p[0]*gp+sl(kT)); dL=-I*pi*kap**2/(k1[0]*k2[0])*gp
    Z=dS(k2)@S(k2)@gm+dL+gm@S(k1)@dS(k1)
    Zc=(-I*pi*sl(k2))@S(k2)@gm+I*pi*gm+gm@S(k1)@(-I*pi*sl(k1))
    print(kin,'Z def',{a:np.round(b,5) for a,b in comps(Z).items()},' Z cov', {a:np.round(b,5) for a,b in comps(Zc).items()})
    print('   gm Z gm',np.abs(gm@Z@gm).max(),' gp Z gp',np.abs(gp@Z@gp).max(), ' S2 Z S1 good (gp..gm)',np.abs(gp@gm@S(k2)@Z@S(k1)@gm@gp).max())

G={'+':gp,'-':gm,'1':g1,'2':g2}
print('handbag side: target leg k -> photon vertex -> cut quark kp on shell; C = full target correlator')
for (K,Km,Qp,kap) in [(3.,-0.4,-1.,0.5),(2.,0.3,-1.5,1.2)]:
  for phi in (0.3,):
    k=np.array([K,Km,kap*np.cos(phi),kap*np.sin(phi)]); kpp=K+Qp; kp=np.array([kpp,kap**2/(2*kpp),k[2],k[3]])
    kT=np.array([0,0,k[2],k[3]])
    dS=-I*pi*(kap**2/K*gp+sl(kT)); Sk=S(k)
    dL={'-':-I*pi*kap**2/(K*kpp)*gp,'+':0*gp,'1':0*gp,'2':0*gp}
    for cn,C in (('C=g-',gm),('C=k/',sl(k)),('C=g+',gp)):
      out=[]
      for mu in '+-12':
        for nu in '+-12':
          # left amplitude defect: [dL^mu + gamma^mu S(k) dS] (C already includes S(k) on both sides)
          Y=dL[mu]+G[mu]@Sk@dS
          out.append(f"{mu}{nu}:{np.trace(sl(kp)@Y@C@G[nu]).imag:+.4f}")
      print((K,Km,Qp,kap),cn,' '.join(out))
