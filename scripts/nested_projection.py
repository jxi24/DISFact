"""#352. Real and virtual cuts of a vertex inside a ladder, fixed positive plus fractions."""
import sys
from pathlib import Path
import itertools
import numpy as np

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here),str(here/'review')]
import regions_k4 as R
from gluon_pointwise import Setup, g0, gi, split, prof

real = np.longdouble
g0 = g0.astype(np.clongdouble)
Gp, Gm = (g0+gi[2])/np.sqrt(real(2)), (g0-gi[2])/np.sqrt(real(2))
G1, G2 = gi[:2]

metric = [(Gp,Gm,-1),(Gm,Gp,-1),(G1,G1,1),(G2,G2,1)]
pairs = {'A':(0,6),'B':(1,5),'C':(2,5)}


def project(X):
    return Gm*np.trace(Gp@X)/4


def slash(v):
    return v[0]*Gm+v[1]*Gp-v[2]*G1-v[3]*G2


def sq(v):
    return 2*v[0]*v[1]-v[2:]@v[2:]


def propagator(v):
    return slash(v)/sq(v)


def hat(v):
    return np.array([v[0],0.,0.,0.])


def gluon(p,m,angle):
    t = np.sqrt(2*p*m)
    return np.array([p,m,t*np.cos(angle),t*np.sin(angle)])


def kept(chain,old):
    ends = set()
    out = ''
    for c in reversed(chain):
        if not ends or (not old and ends.isdisjoint(pairs[c])):
            out = c+out
            ends.update(pairs[c])
    return out


def value(S,l,u,phi,chain,old,virtual=False):
    # The inflow sets for A,B,C contain k, then k,l, then k,l,u.
    # r=k-l and v=r-u. C projects the photon block.
    P,q = (S.P0,S.q0) if chain else (S.P,S.q)
    k = np.array([0.,S.km,*S.kT])
    r = (hat(k) if 'A' in chain else k)-l
    v = (hat(r) if 'B' in chain else r)-u
    q4 = np.array([*q,0.,0.])
    # Virtual: h=r+q is cut, w=v+q is left of the cut.
    # Real: h=v+q is cut, w=r+q is right of the cut.
    h = (r if virtual else v)+q4
    if 'C' in chain or (virtual and 'B' in chain):
        h = hat(h)+np.array([0.,q[1],0.,0.])
    if h[1] <= 0:
        return np.zeros(2)
    h[0] = h[2:]@h[2:]/(2*h[1])
    r[0] = h[0]-q[0]+(0 if virtual else u[0])
    v[0] = r[0]-u[0]
    w = h+(-1 if virtual else 1)*(hat(u) if 'C' in chain else u)
    cuts = kept(chain,old)
    X = project(phi) if 'A' in cuts else phi
    X = sum(s*a@X@b for a,b,s in metric)
    D = propagator(r)
    X = D@X@D
    if 'B' in cuts:
        X = project(X)
    U,H,W = propagator(v),slash(h),propagator(w)
    ps = P[0]*Gm+P[1]*Gp
    total = np.zeros(2,np.clongdouble)
    # K gluon at b in C has slash(hat u)/u+ = gamma^-.
    for a,b,sgn in ([(Gp,Gm,-1)] if 'C' in chain else metric):
        Y = U@a@X
        if 'C' in cuts:
            Y = project(Y)
        Z = H@b@W if virtual else W@b@H
        gval = sum(s*np.trace(Z@m@Y@n) for m,n,s in metric)
        pp = np.trace(Z@ps@Y@ps)
        total += sgn*np.array([i*gval+j*pp for i,j in split(P,q,S.Q2)])
    # Per d log(l-) d log(u-) at fixed plus fractions and azimuths:
    # d²lT = l- dl+ dφ cancels the cut Jacobian. For virtual u the
    # transverse measure at fixed uT²/(2 u-) supplies u- instead.
    weight = u[1]/sq(u) if virtual else 1.
    return weight*total.real*prof(r[0]+l[0])*l[1]*u[1]/h[1]


chains = [''.join(s) for n in range(4) for s in itertools.combinations('ABC',n)]


def remainder(S,l,u,phi,old,virtual=False):
    terms = {c:value(S,l,u,phi,c,old,virtual) for c in chains}
    return sum((-1)**len(c)*terms[c] for c in chains)


def check_graph(virtual):
    # T,x,a,cL,b,cR,y in quark flow order.
    kinds = [('t',)]+[('cur' if i in (3,5) else 'qqg',0) for i in range(1,7)]
    graph = R.G(kinds,[True,True,True,True,virtual,False,False],
                [(i,(i+1)%7,R.q) for i in range(7)]+[(1,6,R.g_),(2,4,R.g_)])
    assert not graph.dis() and sum(R.gp[k[0]] for k in kinds) == 4
    allowed = [s for s in R.subsets([0,1,2,4,6]) if 0 in s and not graph.region(s)]
    assert len(allowed) == 6
    active = [s for s in allowed if (1 in s) == (6 in s)]
    assert active == [{0},{0,1,6},{0,1,2,6}]
    for c,s in zip('ABC',active):
        assert tuple(i for i in range(7) if (i in s)!=((i+1)%7 in s)) == pairs[c]
    assert kept('ABC',False) == 'AC' and kept('ABC',True) == 'C'
    assert kept('BC',False) == 'C'
    # The hard rung end and the adjacent internal line give gamma^- gamma^-.
    assert np.allclose(Gm@Gm,0)
    assert np.allclose(project(Gm-.5*G1+.3*G2),Gm)
    assert np.allclose(project(Gm),Gm)


def density(t,path,virtual,phi):
    # Average absolute values after the eight-term subtraction.
    rows = []
    for km,kt in [(-.35,(.5,-.4)),(-.71,(-.3,.2))]:
        S = Setup(20,km,kt)
        for alpha,beta in ((.2,1.7),(2.1,-.6),(-.8,.7)):
            l = gluon(.18,t**path[0],alpha)
            u = gluon(.13,t**path[1],beta)
            if virtual:
                # Fixed u_T²/(2 u+ u-) away from the virtual propagator pole.
                u[2:] *= 1.5
            rows.append([abs(remainder(S,l,u,phi,old,virtual)) for old in (False,True)])
    return np.mean(rows,axis=0)


def main():
    print('cut  powers of l-,u-   B137 F1,F2    old F1,F2')
    for virtual in (False,True):
        check_graph(virtual)
        for path in ((1,0),(0,1),(1,1),(1,2),(2,1)):
            t = np.logspace(-3,-4.5,7,dtype=real)
            data = np.array([density(z,path,virtual,Gm-.5*G1+.3*G2) for z in t])
            # Single-power fits in log t, retaining absolute endpoint densities.
            logs = np.log(t)
            dx = logs-logs.mean()
            power = np.einsum('i,ijk->jk',dx,np.log(data))/(dx@dx)
            print('virt' if virtual else 'real',path,
                  *(f'{x:8.3f}' for x in power.ravel()))
            assert np.all(power[0] > .25)
            if path in ((1,0),(1,1),(2,1)):
                assert np.all(power[1] < -.25)
            plain = density(t[0],path,virtual,Gm)
            assert np.allclose(plain[0],plain[1],rtol=1e-6,atol=1e-13)

        # The L-shaped boundary max(i,j)=n on the dyadic log grid.
        # Include the diagonal once. Sum absolute densities, not amplitudes.
        previous = None
        for n in (3,6,9,12):
            boundary = [(n,n)]+[(i,n) for i in range(n)]+[(n,j) for j in range(n)]
            mass = sum(density(real(.5),p,virtual,Gm-.5*G1+.3*G2) for p in boundary)
            print('shell',n,*(f'{x:.5g}' for x in mass.ravel()))
            if previous is not None:
                assert np.all(mass[0] < .6*previous[0])
                assert np.all(mass[1] > 2*previous[1])
            previous = mass


if __name__ == '__main__':
    main()
