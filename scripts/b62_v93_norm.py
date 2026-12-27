"""[R.15a.3.p2] V9.3 c, normalization of [v105]: the four l- integrals with the constants of the Lean lemmas
(vertexLeftK/cross_line kappa, vertexLeftNumMat at d = 4, vertexLeftPairConst, vertexLeftE), common factor hard*pref*S = 1 removed.
Compared with c*(tree numerator), c = i pi kappa, tree matrix -ab1 g^mu p7 g_mu + ab2 P p7 P. Expected +1, -1, +2, 0."""
import numpy as np
rng=np.random.default_rng(5); I=1j; pi=np.pi
s0=np.eye(2);S=[np.array([[0,1],[1,0]],complex),np.array([[0,-I],[I,0]]),np.diag([1,-1]).astype(complex)]
g0=np.kron(S[2],s0);g=[np.kron(I*S[1],s) for s in S]
n=(g0-g[2])/2**.5; nb=(g0+g[2])/2**.5; G=[n,nb,-g[0],-g[1]]     # slash(p,m,w)=p n+m nb-w.g
sl=lambda p,m,w=(0,0): p*G[0]+m*G[1]+w[0]*G[2]+w[1]*G[3]
mets=[(g0,1),(g[0],-1),(g[1],-1),(g[2],-1)]
e2=0.7; kap=-I*(I)*(-I)*e2*((I*4*pi)**2*I*I); c=I*pi*kap; ab=(0.83,-0.41)
def num(P,p7,b,a): # vertexLeftNumMat at d=4, lsq=0
    cr=-4*a@p7@b-4*p7@a@b; crP=P@p7@(2*a@b@P-2*P@b@a-2*b@P@a)
    return -ab[0]*cr+ab[1]*crP
born=lambda P,p7: -ab[0]*sum(s*m@p7@m for m,s in mets)+ab[1]*P@p7@P
def lone(y,k): return y[k]*y[(k+1)%3]<0 and y[k]*y[(k+2)%3]<0
def A0(y,r,rho,m):
    t=0
    for k in range(3):
        if not lone(y,k): continue
        a,b=(k+1)%3,(k+2)%3; Gj=lambda j:(rho[j]-rho[k])/(y[j]-y[k]); W=lambda j:rho[j]-rho[k]+y[k]*(Gj(a)+Gj(b))
        f=lambda j:(((rho[j]-rho[k])**2).sum()/2-y[j]*(r[j]-r[k]))/(y[j]-y[k])
        e=r[0]+r[1]-2*r[k]+f(a)+f(b)+y[k]*((Gj(a)**2).sum()+(Gj(b)**2).sum()+Gj(a)@Gj(b))
        br=e*m[0,0]+y[1]*m[0,1]+y[0]*m[1,0]+W(1)[0]*m[0,2]+W(1)[1]*m[0,3]+W(0)[0]*m[2,0]+W(0)[1]*m[3,0]+y[k]*(m[2,2]+m[3,3])
        t+=I*pi*np.sign(y[k])/((y[a]-y[k])*(y[b]-y[k]))*br
    return t
x7,w7=np.polynomial.legendre.leggauss(40)
def integ(M,r,rho,m):
    p=sorted(set(-np.array(M))); return sum((b-a)/2*sum(w*A0((a+b)/2+(b-a)/2*x+np.array(M),r,rho,m) for x,w in zip(x7,w7)) for a,b in zip(p,p[1:]))
bil=lambda P,p7,phi:np.array([[-.5*kap*phi(num(P,p7,X,Y)) for Y in G] for X in G])
for s,x,rq,km in ((1,1,1,.75),(-1,1,1,-1.6),(1,-1,1,2.2),(-1,-1,1,-.3)):
    qp,qm=-1.4,2.7; lo=km; kt=rng.normal(size=2); de=s*x*lo; e=s*rq*qm
    # b : p7 on shell, P+ = exactPlus
    m7=x*lo+rq*qm; p7p=((x*kt)**2).sum()/2/m7; Pp=x*(p7p-rq*qp)
    p7=sl(p7p,m7,x*kt); P=sl(1.3,.2); A=rng.normal(size=(4,4))+I*rng.normal(size=(4,4)); phi=lambda X:np.sum(A*X)
    r=np.array([s*(x*Pp+rq*qp),s*x*Pp,0]); rho=np.array([s*x*kt,s*x*kt,0*kt])
    vb=integ([de+e,de,0],r,rho,bil(P,p7,phi))
    # T0 b : projected, S*gamma(0,1,0) -> 1, so phi0(X)=tr(X n/2)/2
    Q=rq*qm; p70=sl(0,Q); P0=sl(1.3,0); phi0=lambda X:np.trace(X@n/2)/2; Pp=-x*rq*qp
    v0=integ([e,0,0],np.array([0,s*x*Pp,0]),np.zeros((3,2)),bil(P0,p70,phi0))
    K=64*pi**2*e2*I*(ab[0]*(2-4))*Q**2      # vertexLeftPairConst
    v1=I*pi*K*s/(2*e); T0B=c*phi0(born(P0,p70))
    print([np.round(z,10) for z in (vb/(c*phi(born(P,p7))),v0/T0B,v1/T0B,(vb-v0-v1)/(c*phi(born(P,p7))-T0B))])
