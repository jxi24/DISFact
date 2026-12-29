"""#321. Projected real and virtual hard subgraphs, no DIS integrals.

Run python3 -I scripts/target_st_check.py (NumPy). Metric +---, all
momenta entering the displayed cubic tensor. See NOTES/target-st-study.md.
"""
from itertools import combinations

import numpy as np

ETA = np.array([1., -1., -1., -1.])
G = np.diag(ETA)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
D = np.array([np.kron(Z, np.eye(2)), *(np.kron(1j*Y, s) for s in (X, Y, Z))])


def slash(p):
    return np.einsum('m,mij->ij', ETA*p, D)


def prop(p):
    s = p @ G @ p
    assert abs(s) > 1.e-8
    return slash(p)/s


def contract(p, a):
    return np.einsum('m,mij->ij', ETA*p, a)


def cubic(k, l, h):
    # V(k,-l,h), with h = l-k. Contract only the incoming K leg.
    v = (np.einsum('am,n->amn', G, k+l)
         + np.einsum('mn,a->amn', G, -l-h)
         + np.einsum('na,m->amn', G, h-k))
    return np.einsum('a,amn->mn', ETA*k, v)


def test(Q, z, c, pol):
    P = Q*np.array([1., 0., 0., 1.])
    q = Q*np.array([0., 0., 0., -1.])
    l = Q/2*np.array([1., np.sqrt(1-c*c), 0., c])
    r = P+q-l
    k, p = z*P, (1-z)*P
    h = l-k
    h2 = h @ G @ h
    V = D[pol]
    S, U = D @ prop(P+q) @ V, V @ prop(P-l) @ D
    Sp = D @ prop(p+q) @ V
    J = Sp+U
    C = cubic(k, l, h)
    np.testing.assert_allclose(C, h2*G-np.outer(h, h)+np.outer(l, l),
                               atol=1.e-12*Q**2)
    # Project equations onto the two massless quark lines.
    def check(a):
        assert np.linalg.norm(slash(r) @ a @ slash(P))/Q < 1.e-10

    check(contract(h, J))
    check(contract(l, S+U))
    # Fundamental colors a=1,b=2 on the upper two SU(3) components.
    # On the first component ba=-i/4, ab=+i/4. Divide out ba.
    ba, ab = 1., -1.
    comm = ba-ab
    K = slash(k)
    B = (ba*D @ prop(P+q) @ K @ prop(p+q) @ V
         + ab*K @ prop(r-k) @ Sp
         + ab*K @ prop(r-k) @ V @ prop(p-l) @ D
         + ab*V @ prop(P-l) @ K @ prop(p-l) @ D)
    A = -comm*np.einsum('mn,nij->mij', C @ G, J)/h2
    W = -ba*(S+U)
    L = -comm*l[:, None, None]*contract(l, J)/h2
    check(B+A-W-L)

    def cut(a, b):
        bar = D[0] @ b.conj().swapaxes(-1, -2) @ D[0]
        return np.einsum('m,mii->', -ETA, slash(r) @ a @ slash(P) @ bar).real

    left = B+A
    single = cut(left-W, S)
    other = cut(left-W, U)
    k3 = cut(left-W, S+U)
    k4 = cut(left, left)-cut(W, W)
    wrong = cut(B-A-W, S+U)
    assert abs(k3) < 1.e-10 and abs(k4) < 1.e-10
    return np.array([single, other, k3, k4, wrong])



def topology(left, right):
    """Check the Q-TLEG subset condition and hard bridges at A={T}."""
    edges = []
    def tree(side, word):
        # V = current, B = radiation from quark, K = incoming target gluon
        # on quark, G = cubic vertex on the radiated gluon.
        line = ['T'] + [side+x for x in word if x != 'G']
        edges.extend(zip(line, line[1:]))
        if 'K' in word:
            edges.append(('T', side+'K'))
        if 'G' in word:
            edges.extend([('T', side+'G'), (side+'G', side+'B')])
        return line[-1], side+('G' if 'G' in word else 'B')

    l, r = tree('L', left), tree('R', right)
    edges.extend(zip(l, r))
    eligible = sorted({v for e in edges for v in e} - {'T', 'LV', 'RV'})
    for n in range(1, len(eligible)+1):
        for xs in combinations(eligible, n):
            # Even a disconnected set must pass here (a stronger test).
            exit_vertices = [v for e in edges for u, v in (e, e[::-1])
                             if u in xs and v not in xs]
            exits = sum(v != 'T' for v in exit_vertices)
            if 'T' in exit_vertices and exits <= 1:
                return False
            # Any nonempty photon-free hard set needs two hard exits,
            # so no single uncut edge can isolate it.
            assert exits >= 2
    return True


def topologies():
    plain = ['VB', 'BV']
    k_trees = ['VKB', 'VBK', 'BVK', 'BKV', 'VBG', 'BVG']
    for l in k_trees:
        for r in plain+k_trees:
            assert topology(l, r)
    for missing in ('KVB', 'KBV'):
        assert not topology(missing, 'VB')
    print('Q-TLEG and hard bridges: 12 + 36 retained, 2 negative controls')


if __name__ == '__main__':
    topologies()
    print('Q      k3:S         k3:U       k3:sum      k4:diff     flipped-ggg')
    ref = test(1, .3, .2, 1)
    assert abs(ref[0]) > 1 and abs(ref[-1]) > 1
    for scale in (1, 10, 100, 1000):
        result = test(scale, .3, .2, 1)
        np.testing.assert_allclose(result, ref, atol=1.e-10)
        print(f'{scale:4d}', *(f'{x:12.5g}' for x in result))
    for fraction in (.13, .3, .63, .87):
        for cosine in (-.75, -.28, .2, .82):
            for index in (1, 2):
                test(10, fraction, cosine, index)
    print('32 additional off-pole points passed')


def color_check():
    # SU(3) generators in the fundamental representation, tr(t_a t_b)=δ_ab/2.
    basis = np.eye(3)
    ts = []
    for i, j in combinations(range(3), 2):
        e = np.outer(basis[i], basis[j])
        ts.extend([(e+e.T)/2, (e-e.T)/(2j)])
    ts.extend([np.diag([1, -1, 0])/2, np.diag([1, 1, -2])/np.sqrt(12)])
    for a in ts:
        casimir = sum(b @ b @ a for b in ts)
        inner = sum(b @ a @ b for b in ts)
        triple = sum((2*np.trace((a @ b-b @ a) @ c)) * (c @ b)
                     for b in ts for c in ts)
        for actual, coefficient in [(casimir, 4/3), (inner, -1/6), (triple, 3/2)]:
            np.testing.assert_allclose(actual, coefficient*a, atol=1.e-13)


def virtual(a, q, k, l, pol, cut):
    # The target emits a and k, and the photon injects q.
    A, p, r, b = a+k, a+q, a+q+k, l+k
    u, w = p-l, a-l
    ll, bb = l @ G @ l, b @ G @ b
    assert min(abs(ll), abs(bb)) > 1.e-8
    K, V = slash(k), D[pol]
    Sp, Su, Sw = prop(p), prop(u), prop(w)
    Sv, Sy = prop(r-l), prop(A-l)
    cf, ca = 4/3, 3/2  # ca here denotes C_A/2
    def pair(M):
        return sum(sign * d @ M @ d for sign, d in zip(ETA, D))

    # Both routings share the struck and spanning numerators.
    def middle(L, H):
        return L @ Sp @ V + L @ V @ H

    M = middle(Su, Sw)
    Ml = pair(M)
    # Direct insertions between the two quark-gluon vertices X and Y:
    # VXKY, XVKY, XKVY. K is contracted with its full momentum.
    inside = (cf-ca)*pair(Sv @ K @ Su @ Sp @ V + Sv @ K @ Su @ V @ Sw
                          + Sv @ V @ Sy @ K @ Sw)/ll
    # X sees l, Y sees b. VVV slots (k,l,-b) all incoming.
    tensor = G @ cubic(k, -l, -b) @ G
    triple = ca*sum(tensor[i, j]*D[j] @ M @ D[i]
                    for i in range(4) for j in range(4))/(ll*bb)
    # VXYK, XVYK. VKXY has a final external propagator and is handled
    # only in the off-shell test below.
    after = cf*K @ Sp @ Ml/ll
    before = cf*pair(Sv) @ prop(r) @ K @ Sp @ V/ll if not cut else 0
    direct = inside + triple + after + before

    # Independently reconstruct external endpoints, routing shift and
    # longitudinal part. Never replace a translated integrand by itself.
    Mr = pair(middle(Sv, Sy))
    delta = ca*(Mr/ll-Ml/bb)
    endpoint = cf*(slash(r) @ Sp @ Ml-Mr)/ll
    if not cut:
        endpoint += cf*pair(Sv) @ (Sp-prop(r)) @ V/ll
    R = slash(l) @ M @ slash(l) - slash(b) @ M @ slash(b)
    residue = ca*R/(ll*bb)
    total = endpoint + delta + residue
    scale = max(np.linalg.norm(direct), np.linalg.norm(total))
    rel = np.linalg.norm(direct-total)/scale
    wrong = np.linalg.norm(direct-2*triple-total)/scale
    assert rel < 1.e-10
    if cut:
        assert abs(r @ G @ r) < 1.e-10
        project = lambda x: slash(r) @ x @ slash(A)
        born = project(V)
        # Ratio of the coefficient of the unintegrated two-propagator
        # denominator to a nonzero projected tree component.
        coeff = project((direct-endpoint-delta)*(ll*bb/ca))
        ratio = (np.vdot(born, coeff)/np.vdot(born, born)).real
        expected = project(-K @ M @ slash(l) - slash(b) @ M @ K)
        error = np.linalg.norm(coeff-expected)/np.linalg.norm(born)
        return rel, wrong, ratio, error
    return rel, wrong


def virtual_tests():
    color_check()
    A = np.array([.5, 0, 0, .5])
    q = np.array([0., 0., 0., -1.])
    l = np.array([.26, -.23, .19, -.38])
    offset = np.array([0., .17, -.11, 0.])
    k = .3*A+offset
    # Keep the final leg off shell to test all five orderings and both
    # cubic graphs. The uncontracted tree amplitude has no cut here.
    rel, wrong = virtual(A-k, q+.08*np.array([1., 0, 0, 0]), k, l, 1, False)
    assert wrong > 1.e-3
    print(f'virtual off-shell relative error {rel:.3g}, flipped-ggg {wrong:.4g}')
    rng = np.random.default_rng(321)
    trials = [virtual(*rng.normal(size=(4, 4)), i % 4, False)[0] for i in range(64)]
    print(f'64 random off-shell points: max relative error {max(trials):.3g}')
    for scale in (1, 10, 100, 1000):
        k = .3*scale*A + offset
        rel, wrong, ratio, deviation = virtual(scale*A-k, scale*q, k, scale*l, 1, True)
        assert deviation < 1.e-10
        print(f'cut Q={scale:4} ratio {ratio:10.6f} identity error {deviation:.5g}')
        for z in (.15, .3, .8):
            k = z*scale*A
            for pol in (1, 2):
                assert virtual(scale*A-k, scale*q, k, scale*l, pol, True)[3] < 1.e-10
    print('24 exactly collinear projections passed')


if __name__ == '__main__':
    virtual_tests()


def projected_currents(z, pol, ba, ab):
    # Fixed Q=1, cos(theta)=-0.34. Both sides have the same external cut.
    c = -0.34
    P = np.array([1., 0., 0., 1.])
    q = np.array([0., 0., 0., -1.])
    ell = 0.5*np.array([1., np.sqrt(1-c*c), 0., c])
    r = P+q-ell
    k, p = z*P, (1-z)*P
    h = ell-k
    V, K = D[pol], slash(k)
    s = D @ prop(P+q) @ V
    u = V @ prop(P-ell) @ D
    sp = D @ prop(p+q) @ V
    insertions = (ba*D @ prop(P+q) @ K @ prop(p+q) @ V
                  + ab*K @ prop(r-k) @ sp
                  + ab*K @ prop(r-k) @ V @ prop(p-ell) @ D
                  + ab*V @ prop(P-ell) @ K @ prop(p-ell) @ D)
    three = -(ba-ab)*np.einsum('mn,nij->mij', cubic(k, ell, h) @ G, sp+u)/(h @ G @ h)
    return insertions+three, -ba*(s+u), s+u, P, r


def open_cut(a, b, P, r):
    # Retain the complex matrix on both massless projected incoming indices.
    bar = D[0] @ b.conj().swapaxes(-1, -2) @ D[0]
    return slash(P) @ np.einsum('m,mij->ij', -ETA, bar @ slash(r) @ a) @ slash(P)


def matrix_checks():
    errors = []
    for ba, ab in [(1, 0), (0, 1), (1, 1), (1+2j, -0.8+0.2j)]:
        for mu in range(4):
            a, w, _, P, r = projected_currents(0.21, mu, ba, ab)
            for nu in range(4):
                b, v, j, _, _ = projected_currents(0.62, nu, ba, ab)
                k3 = open_cut(a-w, j, P, r)
                k4 = open_cut(a, b, P, r)-open_cut(w, v, P, r)
                errors.extend([np.linalg.norm(k3), np.linalg.norm(k4)])
    assert len(errors) == 128 and np.all(np.asarray(errors) < 1.e-10)
    print('max complex matrix residual', max(errors), 'over', len(errors), 'comparisons')


if __name__ == '__main__':
    matrix_checks()
