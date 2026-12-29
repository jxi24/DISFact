"""#348. Colour and hard-angle power tests in the k=4 pure singlet.
Run python3 -I scripts/attachment_classes.py with NumPy.
"""
from itertools import permutations, product
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pure_singlet_regions import g, metric, plus, regions, slash, square, spin


def key(k,graph):
    """Specialization to the oriented quark graphs of review/regions_k4.py."""
    if k <= 2:
        return k,tuple(graph.k),tuple(graph.e)
    # Only internal quark segments convey photon connectivity. Stop at T.
    blocks = []
    for start in sorted(graph.ph):
        seen = {start}
        todo = [start]
        while todo:
            i = todo.pop()
            for _,a,b,f in graph.d:
                if a == i and b and b not in seen and f[0] in ('q','a'):
                    seen.add(b)
                    todo.append(b)
        word = tuple(sorted(graph.k[v][1] for v in seen & graph.ph))
        if start == min(seen & graph.ph):
            blocks.append((word,any(a in seen and b == 0 and f[0] in ('q','a')
                                    for _,a,b,f in graph.d)))
    target = tuple(sorted(f for _,a,_,f in graph.d if a == 0))
    return k,target,tuple(sorted(blocks))


def check_assignments():
    kinds = [('t',)] + [('cur',0)]*2 + [('qqg',1)]*2 + [('qqg',0)]*2
    base = [(0,3,regions.p),(3,4,regions.p),(4,0,regions.p),
            (3,5,regions.g_),(4,6,regions.g_)]
    keys, surviving = set(), []
    accepted = 0
    # Fix the directed target flow and photon sides. Every cyclic order
    # on the fermion loop occurs once, anchored at vertex 1.
    for perm in permutations((2,5,6)):
        ring = (1,*perm,1)
        edges = base+[(i,j,regions.q) for i,j in zip(ring,ring[1:])]
        for a,b in product((True,False),repeat=2):
            graph = regions.G(kinds,[True,True,False,True,False,a,b],edges)
            if graph.dis():
                continue
            accepted += 1
            keys.add(key(4,graph))
            # Each side needs inflow from the target and exactly two
            # fermion cuts on the loop for this hard two-body channel.
            if a and not b and sum(graph.cut(i,j) for i,j in zip(ring,ring[1:])) == 2:
                surviving.append(perm)
    assert accepted == 24 and len(keys) == 1 and len(surviving) == 4
    print('accepted assignments',accepted,'pure singlet keys',len(keys),'two-body orderings',len(surviving))


def colour():
    """SU(3) generators, averaged incoming colour. Test zero colour channels."""
    units = np.eye(9).reshape(3,3,3,3)
    gens = []
    for i,j in ((0,1),(0,2),(1,2)):
        gens += [(units[i,j]+units[j,i])/2, (units[i,j]-units[j,i])/(2j)]
    t = np.array(gens + [np.diag([1,-1,0])/2, np.diag([1,1,-2])/np.sqrt(12)])
    tr2 = np.einsum('aij,bji->ab', t,t)
    assert np.allclose(tr2, np.eye(8)/2)
    assert np.allclose(t.trace(axis1=1,axis2=2), 0)
    f = (-2j*np.einsum('abij,cji->abc', t[:,None]@t-t@t[:,None], t)).real
    assert np.allclose(np.einsum('acd,bcd->ab', f,f), 3*np.eye(8))
    # A three-gluon junction ending on the two-insertion photon loop.
    assert np.allclose(np.einsum('abc,bc->a', f,tr2), 0)
    # Closed ghost pair on a single exchange, including the loop sign.
    ghost = -np.einsum('acd,bcd->ab', f,f)
    assert np.allclose(ghost@t.trace(axis1=1,axis2=2), 0)
    # The lonely photon-loop insertion also kills a quartic tadpole
    # or two three-gluon insertions in the exchanged propagator.
    assert np.allclose(np.einsum('acd,bcd,b->a',f,f,t.trace(axis1=1,axis2=2)),0)
    for h in t:
        assert abs(sum(np.trace(h@u@u) for u in t)) < 1e-12
    factor = np.einsum('ab,ab',tr2,tr2).real/3
    assert np.isclose(factor, 2/3)
    return factor


def hard(k, q, y, phi):
    W = k+q
    rel = np.sqrt(y*(1-y)*square(W))*np.array([np.cos(phi),np.sin(phi)])
    rt = y*W[2:]+rel
    rp = y*W[0]
    r = np.array([rp,rt@rt/(2*rp),*rt])
    l = W-r
    assert max(abs(square(v)) for v in (l,r)) < 1e-12*square(W)
    a,b = k-r,l-k
    h = np.array([g[:,None]@slash(a)@g[None,:]/square(a),
                  g[None,:]@slash(b)@g[:,None]/square(b)])
    return spin(l).conj().T@g[0]@h@spin(r)


def project(amplitudes, Q):
    # P=(Q,0,0,0) in light-cone coordinates. P.q=2.5 Q², d=4.
    pq = 2.5*Q**2
    pt2 = pq**2/Q**2
    P = Q*np.array([1,0,0,-1])/np.sqrt(2)
    m = -np.diag(metric)
    pp = np.outer(P,P)/pt2
    projectors = np.array([.5*(m+pp), pq/(2*pt2)*(m+3*pp)])
    a = amplitudes.reshape(len(amplitudes),4,-1)
    diagonal = np.einsum('imn,amk,ank->ia',projectors,a,a.conj()).real
    interference = 2*np.einsum('imn,mk,nk->i',projectors,a[0],a[1].conj()).real
    return np.column_stack((diagonal[:,:2],interference,diagonal[:,2:]))


def sample(Q,y,phi):
    p = np.array([.8*Q,0.,0.,0.])
    pf = np.array([.3*Q,.45/(.6*Q),-.6,-.3])
    k = p-pf
    q = np.array([-.2*Q,2.5*Q,0.,0.])
    J = spin(pf).conj().T@g[0]@g@spin(p)/square(k)
    h = hard(k,q,y,phi)
    raw = np.einsum('n,nij,amnkl->amijkl',metric,J,h)
    full = raw.sum(axis=0)
    # D2 on both slots. Use a separate two-body state for the collinear hard part.
    jt = J[1:3]-k[2:,None,None]*np.einsum('n,nij->ij',plus,J)/k[0]
    hc = hard(np.array([k[0],0.,0.,0.]),q,y,phi)
    leading = -np.einsum('nij,amnkl->mijkl',jt,hc[:,:,1:3])
    naive = -np.einsum('nij,amnkl->mijkl',J[1:3],hc[:,:,1:3])
    return project(np.array([raw[0],raw[1],full,leading,naive]), Q)


def main():
    check_assignments()
    c = colour()
    print('colour',c,'   entries: 11, 22, 12+21, full, D2, plain, full-D2')
    for y in (.2,.45,.7):
        rows = []
        for Q in (20.,60.,180.,540.):
            vals = c*np.mean([sample(Q,y,p) for p in np.arange(16)*np.pi/8],axis=0)
            rows.append(np.column_stack((vals,vals[:,3]-vals[:,4])))
        refined = c*np.mean([sample(540.,y,p) for p in np.arange(32)*np.pi/16],axis=0)
        assert np.max(np.abs(rows[-1][:,3:6]-refined[:,3:6])) < 1e-10
        for i in range(2):
            v = np.array(rows)[:,i,:]
            power = np.log(np.abs(v[-1]/v[-2]))/np.log(3)
            print(f'y={y:.2f} F{i+1} Q=540', *(f'{x:.7g}' for x in v[-1]))
            print('last-step powers', *(f'{x:.4f}' for x in power))
            assert np.allclose(power[:3], 2, atol=.02)
            assert np.allclose(power[3:6], 0, atol=.01)
            assert abs(power[6]+2) < .08
            assert np.isclose(v[-1,4]/v[-1,5],2.92,rtol=1e-8)
            assert np.allclose(v[:,:3].sum(axis=1),v[:,3],rtol=1e-9,atol=1e-7)


if __name__ == '__main__':
    main()
