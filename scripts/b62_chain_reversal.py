import numpy as np
rng=np.random.default_rng(1)
s=[np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
I=np.eye(2);Z=np.zeros((2,2))
g=[np.block([[I,Z],[Z,-I]])]+[np.block([[Z,m],[-m,Z]]) for m in s]
met=np.diag([1,-1,-1,-1])
sl=lambda v:sum(v[m]*g[m] for m in range(4))
# tau(X)=S X^T S^-1 with S g^T = g S
A=np.vstack([np.kron(np.eye(4),x)-np.kron(x,np.eye(4)) for x in g])  # x S - S x^T, column-stacked
u,d,vh=np.linalg.svd(A); S=vh[-1].conj().reshape(4,4,order='F')
print('singular values, last two',d[-2:])
tau=lambda X:S@X.T@np.linalg.inv(S)
print('tau(g)=g',max(abs(tau(x)-x).max() for x in g))
P,c,b,a=[rng.normal(size=4)+1j*rng.normal(size=4) for _ in range(4)]
def cm(d,s,c,b,a): 
    G=sl;return (8-2*d)*G(b)@G(c)@G(a)-4*G(a)@G(c)@G(b)-(d-2)*(d-4)*G(c)@G(b)@G(a)+(4-2*d)*G(c)@G(a)@G(b)+s*(d-2)*(4-d)*G(c)
L=sum(met[m,m]*met[n,n]*g[m]@sl(c)@g[n]@sl(b)@g[m]@sl(a)@g[n] for m in range(4) for n in range(4))
R=sum(met[m,m]*met[n,n]*g[n]@sl(a)@g[m]@sl(b)@g[n]@sl(c)@g[m] for m in range(4) for n in range(4))
print('left line = crossMat(4)',abs(L-cm(4,0,c,b,a)).max(),' reversed line = tau(left)',abs(R-tau(L)).max())
Lp=sum(met[n,n]*sl(P)@sl(c)@g[n]@sl(b)@sl(P)@sl(a)@g[n] for n in range(4))
Rp=sum(met[n,n]*g[n]@sl(a)@sl(P)@sl(b)@g[n]@sl(c)@sl(P) for n in range(4))
print('photon momenta mode',abs(Rp-tau(Lp)).max())
np_=np.array([1,0,0,-1.])
piA=lambda X,p,m:np.trace(X@sl(p))*sl(m)
p,m=np.array([1,0,0,-1.]),np.array([1,0,0,1.])
X=rng.normal(size=(4,4))
print('projection commutes with tau',abs(tau(piA(X,p,m))-piA(tau(X),p,m)).max())
