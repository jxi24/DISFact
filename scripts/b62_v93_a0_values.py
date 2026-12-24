"""[R.15a.3.p2] V9.3: `A0(l-)` and its `l-` integral for `b`, `T0 b`, `T1 b`, `T0 T1 b` on vertexLeft at eps = 0 (d = 4, lsq = 0):
residue sum, angle average, 1/tt coefficient. Expected ratios to B, T0B: 1/2, -1/2, 1, 0 (B62). About 2 minutes."""
from mpmath import mp, mpf, mpc, matrix, pi, cos, sin, sqrt, quad, eye, zeros
mp.dps=50
I=mpc(0,1)
# chiral-free Dirac rep, light cone a=(p,m,w): slash = p*n + m*nb - w.g  ; n^2=nb^2=0,{n,nb}=2
def kron(a,b):
    r=zeros(4,4)
    for i in range(2):
        for j in range(2):
            for k in range(2):
                for l in range(2): r[2*i+k,2*j+l]=a[i,j]*b[k,l]
    return r
s0=eye(2); s1=matrix([[0,1],[1,0]]); s2=matrix([[0,-I],[I,0]]); s3=matrix([[1,0],[0,-1]])
g0=kron(s3,s0); g=[kron(I*s2,s) for s in (s1,s2,s3)]
n=(g0-g[2])/sqrt(mpf(2)); nb=(g0+g[2])/sqrt(mpf(2))   # coefficient of plus, minus : a.b=a+b-+a-b+-aT.bT
def sl(p,m,w): return p*n+m*nb-w[0]*g[0]-w[1]*g[1]
mets=[(g0,1),(g[0],-1),(g[1],-1),(g[2],-1)]
tr=lambda M: sum(M[i,i] for i in range(4))
import random
random.seed(3)
rr=lambda: mpf(random.randint(-90,90))/37
qp,qm=mpf(-7)/5,mpf(19)/7
A=matrix(4,4)
for i in range(4):
    for j in range(4): A[i,j]=mpc(rr(),rr())
def proj(A):   # pi_A = nb/2 tr(n A)/2  (coefficient-of-minus matrix, target collinear = plus)
    return n*(tr(nb*A)/4)
def vec(p,m,w): return (p,m,w)
def add(a,b,s=1): return (a[0]+s*b[0],a[1]+s*b[1],(a[2][0]+s*b[2][0],a[2][1]+s*b[2][1]))
def sq(a): return 2*a[0]*a[1]-a[2][0]**2-a[2][1]**2
q=(qp,qm,(mpf(0),mpf(0)))
def line(a_minus,const): return a_minus,const
def integ(kind,k,lm,v):
    # returns oint value /(2 pi i): sum of residues at poles with slope<0 (positive-imag -(b+i eta)/a : a<0)
    k0=k
    kh=(-qp,mpf(0),(mpf(0),mpf(0)))
    K=k if kind in('b','T1') else kh
    l0=(mpf(0),lm,v)
    def dens():
        def L(r): # momentum r + s*(y,0,0) -> slope 2 s r_minus, const sq
            s,p=r; return 2*s*p[1], sq(p)
        kl=(-1,add(K,l0,-1))
        if kind in('b','T0'): return [L((1,l0)),L(kl),L((-1,add(add(K,l0,-1),q)))]
        return [L((1,l0)),L(kl),(-2*qm,mpf(0))]
    D=dens()
    def N(y):
        l=(y,lm,v)
        if kind in('b','T0'):
            B=A if kind=='b' else proj(A)
            t=0
            X=sl(*add(K,q)); Y=sl(*add(add(K,l,-1),q)); Z=sl(*add(K,l,-1))
            for gm,e1 in mets:
                for gr,e2 in mets: t+=e1*e2*tr(gm*X*gr*Y*gm*Z*gr*B)
            return t
        B=A if kind=='T1' else proj(A)
        # numerator with 1/y cancelled: evaluate as given / y
        h=add((-qp-y,mpf(0),(mpf(0),mpf(0))),q)
        t=0
        Pm=proj(sl(*add(K,l,-1))*n*B) if False else None
        M=sl(*add(K,l,-1))*nbar_or*B
        for gm,e1 in mets: t+=e1*tr(gm*sl(*add(kh,q))*sl(*l)*sl(*h)*gm*proj(M))
        return t/y
    res=mpc(0)
    for j,(a,b) in enumerate(D):
        if a<0:
            y=-b/a
            if y==0: y=mpf(10)**-38
            p=mpf(1)
            for i,(c,d) in enumerate(D):
                if i!=j: p*=c*y+d
            res+=N(y)/(a*p)
    return res
def avg(kind,k,lm,tt,n0=24):
    return sum(integ(kind,k,lm,(sqrt(tt)*cos(2*pi*(i+mpf(1)/3)/n0),sqrt(tt)*sin(2*pi*(i+mpf(1)/3)/n0))) for i in range(n0))/n0
def A0(kind,k,lm):
    # G(t)=G0+A/t+B/t^2+C/t^3 : Richardson at t,2t,4t
    t=mpf(10)**9
    f=[avg(kind,k,lm,t*2**i) for i in range(4)]
    d=[(f[i]-f[i+1])*t*2**(i+1) for i in range(3)]   # A + 3/2 B/T..
    e=[2*d[i+1]-d[i] for i in range(2)]
    return (4*e[1]-e[0])/3
gl=lambda f,a,b:(b-a)*sum(w*f(a+(b-a)*x) for x,w in ((mpf(1)/2-sqrt(mpf(15))/10,mpf(5)/18),(mpf(1)/2,mpf(8)/18),(mpf(1)/2+sqrt(mpf(15))/10,mpf(5)/18)))
def born(k,B):
    X=sl(*add(k,q)); return sum(e*tr(gm*X*gm*B) for gm,e in mets)
nbar_or = nb
for km in (mpf(3)/4,mpf(-5)/3):
  k=(-qp,km,(mpf(2)/3,mpf(-1)/5)); kh=(-qp,mpf(0),(mpf(0),mpf(0)))
  B1=born(k,A); B0=born(kh,proj(A))
  print('k-',km)
  for kind in ('b','T0','T1','T0T1'):
      pts=sorted({mpf(0),km,km+qm} if kind=='b' else {mpf(0),qm} if kind=='T0' else {mpf(0),km})
      if kind=='T0T1': pts=[mpf(-1),mpf(0),mpf(1)]
      S=sum(gl(lambda x:A0(kind,k,x),a,b) for a,b in zip(pts,pts[1:]))
      out=max(abs(A0(kind,k,pts[0]-1)),abs(A0(kind,k,pts[-1]+1)))
      print(kind, mp.nstr(S/(B1 if kind=='b' else B0),12),'outside',mp.nstr(out,3),
            'three points in last interval',[mp.nstr(A0(kind,k,pts[-2]+(pts[-1]-pts[-2])*mpf(j)/4),8) for j in(1,2,3)])
