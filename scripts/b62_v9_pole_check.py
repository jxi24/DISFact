#!/usr/bin/env python3
"""V9 check (R.15a.3.p2, k = 2): the l+ integral of the uvLogCoeff of the current vertex at eps = 0.
Run: python3 scripts/b62_v9_pole_check.py   (numpy, a few seconds)
A(l+) = lim t (F(t) - F(inf)), F = circle average at |l_T - kappa k_T|^2 = t of the l- integral (residues; `orient`
= half plane of the one-sided damping [LF.27a]) of  pslash N^nu / denominators,
  Feynman: g^a (p-l) g^nu (k-l) g_a / (D1 D2 D3);  gauge: -(1-xi) l (p-l) g^nu (k-l) l / (D1^2 D2 D3),
D1 = l^2, D2 = (k-l)^2, D3 = (p-l)^2, p = k+q.  l+ != 0, k+, p+ pointwise, as in uvSubValueD (Lebesgue in l+).
Covariant pole (delta_1 ~ xi): int dl+ A = i pi xi pslash g^nu.  Printed: least-squares c / (i pi) and the misfit.
"""
import numpy as np
s0=np.eye(2);sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1])
g=[np.kron(sz,s0)]+[np.kron(1j*sy,s) for s in (sx,sy,sz)]
gp=(g[0]+g[3])/2**.5; gm=(g[0]-g[3])/2**.5
met=[1,-1,-1,-1]; T0=1e3
def sl(v): return gp*v[1]+gm*v[0]-g[1]*v[2]-g[2]*v[3]          # v = (plus, minus, x, y)
def sq(v): return 2*v[0]*v[1]-v[2]**2-v[3]**2
def F(part,nu,k,p,lp,lT,orient):
    l0=np.array([lp,0,lT[0],lT[1]]); e=np.array([0,1.,0,0])
    ls=[(1,l0),(-1,k-l0),(-1,p-l0)]
    a=[2*s*v[0] for s,v in ls]; b=[sq(v) for s,v in ls]; pol=[-b[i]/a[i] for i in range(3)]
    pw=[1,1,1] if part=='F' else [2,1,1]
    up=[i for i in range(3) if a[i]<0]; dn=[i for i in range(3) if a[i]>0]
    if part=='G': use,sgn=(dn,-1) if 0 in up else (up,1)       # convergent: any half plane
    else: use,sgn=(up,1) if orient>0 else (dn,-1)
    R=0
    for i in use:
        l=l0+pol[i]*e; X=sl(p-l); Y=sl(k-l)
        N=sum(met[c]*g[c]@X@nu@Y@g[c] for c in range(4)) if part=='F' else -sl(l)@X@nu@Y@sl(l)
        den=a[i]
        for j in range(3):
            if j!=i: den*=(a[j]*pol[i]+b[j])**pw[j]
        R=R+N/den
    return 2j*np.pi*sgn*R
def A(part,nu,k,p,lp,kap,orient,t0=T0,M=12):
    f=[]
    for t in (t0,2*t0,4*t0):
        s=0
        for m in range(M):
            ph=2*np.pi*(m+.3)/M
            s=s+F(part,nu,k,p,lp,t**.5*np.array([np.cos(ph),np.sin(ph)])+kap*k[2:],orient)
        f.append(s/M)
    d1=f[0]-f[1]; d2=f[1]-f[2]                                  # A/(2t)+3B/(4t^2), A/(4t)+3B/(16 t^2)
    return t0*(4*(2*d2)-2*d1)*1.0 if np.ndim(d1) else 0
def total(part,k,p,kap,orient,right,seg=None):
    pts=seg or sorted({0.,k[0],p[0]}); x,w=np.polynomial.legendre.leggauss(12); c=[];ref=[]
    for nu in (gp,gm,g[1],g[2]):
        T=0
        for lo,hi in zip(pts,pts[1:]):
            for xi,wi in zip(x,w):
                T=T+wi*(hi-lo)/2*A(part,nu,k,p,(lo+hi)/2+xi*(hi-lo)/2,kap,orient)
        c.append((sl(p)@T@right).ravel()); ref.append((sl(p)@nu@right).ravel())
    c=np.concatenate(c); ref=np.concatenate(ref); z=np.vdot(ref,c)/np.vdot(ref,ref)
    return z/(1j*np.pi), np.linalg.norm(c-z*ref)/np.linalg.norm(ref)/np.pi
q=np.array([-1.,3.,0,0])
kT=np.array([.3,-.2]); kp=1.7; K=kp+q[0]; k=np.array([kp,kT@kT/(2*K)-q[1],*kT]); p=k+q
kh=np.array([-q[0],0,0,0]); ph=kh+q
if __name__=='__main__':
    print('p^2 =',sq(p),' k^2 =',sq(k),' phat =',ph)
    for name,kk,pp,r in (('b   ',k,p,np.eye(4)),('T0 b',kh,ph,gm)):
        for part in 'FG':
            for kap in (0,1):
                for o in (1,-1):
                    z,e=total(part,kk,pp,kap,o,r)
                    print(name,'Feynman ' if part=='F' else 'gauge/(1-xi)',f'kappa={kap} orient={o:+d}  c/(i pi) = {z.real:+.5f}{z.imag:+.5f}i  misfit = {e:.1e}')
    for part in 'FG':
        print('outside support, |A|:',part,[f'{np.abs(A(part,g[1],k,p,lp,0,o)).max():.1e}' for lp in (-.7,2.9) for o in (1,-1)])
    # controls: phat+ -> 0 (the piece 0 < l+ < p+ keeps the weight +2 and becomes a delta at l+ = 0) and the t-window
    for e in (.3,.03,.003):
        kk=np.array([1+e,0,.02/(2*e)-3,0]); kk=np.array([1+e,.02/(2*e)-3,.02**.5,0]); pp=kk+q
        z=[total('F',kk,pp,0,1,np.eye(4),seg=sg)[0].real for sg in ([0.,pp[0]],[pp[0],kk[0]])]
        print(f'b, p+ = {e}: 0<l+<p+ {z[0]:+.4f}, p+<l+<k+ {z[1]:+.4f}, sum {sum(z):+.5f}')
    for t in (1e2,1e3,1e4):
        A.__defaults__=(t,12)
        print(f'T0 b Feynman, t0 = {t:.0e}: orient +1, -1:',[f"{total('F',kh,ph,0,o,gm)[0].real:+.5f}" for o in (1,-1)])
    # light-front variables of B99 (A): swap plus and minus (l+ integrated at fixed l-)
    A.__defaults__=(1e4,12); sw=lambda v:np.array([v[1],v[0],v[2],v[3]])
    gp,gm=gm,gp                                                 # sl() then reads swapped vectors
    for name,kk,pp,r in (('b   ',k,p,np.eye(4)),('T0 b',kh,ph,gp)):
        for part in 'FG':
            z,e=total(part,sw(kk),sw(pp),0,1,r); print('B99(A) variables:',name,part,f'c/(i pi) = {z.real:+.5f}  misfit = {e:.1e}')
