"""#350. Fixed-point comparison of line assignments and Ward grouping.
Run python3 -I scripts/pure_singlet_regions.py with NumPy, on main.
"""
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent / 'review'))
import regions_k4 as regions


def topology():
    # Vertices T,cL,cR,x,y,a,b. r is the spectator antiquark, l the hard cut.
    kinds = [('t',)] + [('cur', 0)]*2 + [('qqg', 1)]*2 + [('qqg', 0)]*2
    base = [(0,3,regions.p), (3,4,regions.p), (4,0,regions.p),
            (3,5,regions.g_), (4,6,regions.g_)]
    for left, right in [(1,1), (1,2), (2,1), (2,2)]:
        # 1 joins the antiquark to the gluon vertex, 2 to the photon.
        u, v = (1,5) if left == 1 else (5,1)
        w, z = (6,2) if right == 1 else (2,6)
        ring = [(i,j,regions.q) for i,j in [(u,v),(v,w),(w,z),(z,u)]]
        graph = regions.G(kinds, [True,True,False,True,False,True,False], base+ring)
        assert not graph.dis()
        A = {0,3,4} | ({5} if left == 1 else set()) | ({6} if right == 1 else set())
        bad = graph.region(A)
        assert bad == ({'attach_not_cut'} if left != right else set())
        # A line region adds r to the collinear lines even for two hard endpoints.
        edges = {j for j,(i,k,_) in enumerate(graph.e) if {i,k} <= A} | {6}
        assert 8 not in edges and graph.cut(v,w) and graph.cut(z,u)
        representable = any({j for j,(i,k,_) in enumerate(graph.e) if {i,k} <= S} == edges
                            for S in regions.subsets({0,3,4,5,6}))
        assert representable == (left == right == 1)
        print(f'{left}{right}  A={sorted(A)}  r={v}–{w}  failures={sorted(bad)}')


I = np.eye(2)
X = np.array([[0,1],[1,0]])
Y = np.array([[0,-1j],[1j,0]])
Z = np.diag([1.,-1.])
g = np.array([np.kron(X,I)] + [np.kron(1j*Y,m) for m in (X,Y,Z)])
metric = np.array([1.,-1.,-1.,-1.])
plus = np.array([1.,0,0,1.])/np.sqrt(2)
basis = np.array([(g[0]-g[3])/np.sqrt(2), (g[0]+g[3])/np.sqrt(2), -g[1], -g[2]])


def slash(v):
    return np.einsum('i,ijk->jk', v, basis)


def square(v):
    return 2*v[0]*v[1]-v[2:]@v[2:]


def spin(v):
    # For null v, U U† = slash(v) gamma^0. Avoid a cancellation in traces.
    return slash(v) @ g[0] / np.sqrt(np.sqrt(2)*(v[0]+v[1]))


def point(Q, rt):
    p = np.array([.8*Q,0.,0.,0.])
    pf = np.array([.3*Q,.45/(.6*Q),-.6,-.3])
    k = p-pf
    W = k+np.array([-.2*Q,2.5*Q,0.,0.])
    # Large root for r+, small l+ obtained from l²=0.
    lt = W[2:]-rt
    b = 2*W[0]*W[1]+rt@rt-lt@lt
    rp = (b+np.sqrt(b*b-8*W[1]*W[0]*(rt@rt)))/(4*W[1])
    r = np.array([rp,rt@rt/(2*rp),*rt])
    lm = W[1]-r[1]
    l = np.array([lt@lt/(2*lm),lm,*lt])
    assert np.allclose(l+r,W) and abs(square(r))+abs(square(l)) < 1e-10
    J = spin(pf).conj().T @ g[0] @ g @ spin(p) / square(k)
    a, b = k-r, l-k
    h = np.array([g[:,None] @ slash(a) @ g[None,:] / square(a),
                  g[None,:] @ slash(b) @ g[:,None] / square(b)])
    h = spin(l).conj().T @ g[0] @ h @ spin(r)
    # J' = J - k J+/k+ removes the plus component, retaining the minus slot.
    kc = np.array([k[0]+k[1],0,0,k[0]-k[1]])/np.sqrt(2)
    kc[1:3] = k[2:]
    scalar = np.einsum('n,nij->ij',plus,J)
    projected = J-kc[:,None,None]*scalar/k[0]
    def contract(current):
        return np.einsum('n,nij,amnkl->amijkl', metric,current,h)/Q
    raw, grouped = contract(J), contract(projected)
    error = np.linalg.norm((raw-grouped).sum(axis=0))/np.linalg.norm(raw.sum(axis=0))
    assert error < 1e-8
    def terms(amplitude):
        return -np.einsum('m,amijkl,bmijkl->ab',metric,amplitude,amplitude.conj()).real
    return terms(raw), terms(grouped), error


if __name__ == '__main__':
    topology()
    print('Q   raw 11   12+21   22   sum   projected 11   12+21   22   Ward residual')
    for rt in (np.array([.5,-.4]), np.array([-.2,.7])):
        print('rT',rt)
        previous = None
        for Q in (10,100,1000,10000):
            t,u,err = point(Q,rt)
            print(Q, *(f'{v:.7g}' for v in (t[0,0],t[0,1]+t[1,0],t[1,1],t.sum(),
                                             u[0,0],u[0,1]+u[1,0],u[1,1],err)))
            assert np.isclose(t.sum(),u.sum(),rtol=1e-8)
            if Q >= 1000:
                assert np.allclose(t,previous[0],rtol=.004,atol=0)
                assert np.isclose(u[0,1]*100,previous[1][0,1],rtol=.002,atol=0)
                assert np.isclose(u[1,1]*10000,previous[1][1,1],rtol=.002,atol=0)
            previous = t,u
        assert abs(t[0,0]-t.sum()) > .01*abs(t.sum())
        assert abs(u[0,0]-u.sum()) < 1e-6*abs(u.sum())
