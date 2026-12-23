#!/usr/bin/env python3
"""B94 item 1: two target gluons on the Wilson line (standard library only).

Convention: g_i = plus momentum flowing out of the target; vertex +iG T n (left), propagator i/(p + i eta) (left),
complex conjugate on the right; p = -g on the left, +g on the right (B76).  Orders are written (inner, outer),
inner = next to the operator.  Compared with the hard part: photon vertex, struck quark absorbing inner first.
"""
import random

G = 1.7


def seg(left, p, eta):
    return 1j / (p + 1j * eta) if left else -1j / (p - 1j * eta)


def vert(left):
    return 1j * G if left else -1j * G


def pdf_rule(left, inner, outer, eta, literal=False):
    """Uncut segments: operator-inner carries inner+outer, inner-outer carries outer (Collins (7.51)).
    literal=True: 'absorbed so far' counted from the operator (inner, then inner+outer)."""
    s = -1 if left else 1
    a, b = (inner, inner + outer) if literal else (inner + outer, outer)
    return vert(left) ** 2 * seg(left, s * a, eta) * seg(left, s * b, eta)


def eikonal_identity(rng):
    err = 0.0
    for left in (True, False):
        for _ in range(200):
            g1, g2, eta = rng.uniform(-2, 2), rng.uniform(-2, 2), rng.uniform(0.01, 0.5)
            s = -1 if left else 1
            # i0 as attached to each gluon momentum: the sum carries 2 eta
            d = lambda g, n=1: s * g + (1j if left else -1j) * n * eta
            lhs = 1 / (d(g1) * d(g1 + g2, 2)) + 1 / (d(g2) * d(g1 + g2, 2))
            err = max(err, abs(lhs - 1 / (d(g1) * d(g2))) / abs(lhs))
    return err


# Dirac matrices
I = 1j
PAULI = [[[0, 1], [1, 0]], [[0, -I], [I, 0]], [[1, 0], [0, -1]]]


def gamma(m):
    M = [[0] * 4 for _ in range(4)]
    for a in range(2):
        for b in range(2):
            if m == 0:
                M[a][b + 2] = M[a + 2][b] = int(a == b)
            else:
                M[a][b + 2], M[a + 2][b] = PAULI[m - 1][a][b], -PAULI[m - 1][a][b]
    return M


GS, MET = [gamma(m) for m in range(4)], [1, -1, -1, -1]
R2 = 2 ** 0.5


def slash(p):
    return [[sum(MET[m] * p[m] * GS[m][a][b] for m in range(4)) for b in range(4)] for a in range(4)]


def mul(*Ms):
    A = Ms[0]
    for B in Ms[1:]:
        A = [[sum(A[a][c] * B[c][b] for c in range(len(B))) for b in range(len(B[0]))] for a in range(len(A))]
    return A


def scale(c, A):
    return [[c * x for x in r] for r in A]


def dot(p, q):
    return sum(MET[m] * p[m] * q[m] for m in range(4))


def vec(plus, minus, x):
    """Cartesian components of (v^+, v^-, v_T = (x, 0))."""
    return [(plus + minus) / R2, x, 0, (plus - minus) / R2]


def hard_one(left, g):
    """One K-contracted insertion next to the cut quark: coefficient of the cut slash, divided by n.k."""
    p, s = vec(0, 1.3, 0), -1 if left else 1
    r = [a + s * b for a, b in zip(p, vec(g, 0, 0))]
    A = [slash(p), scale(vert(left) / g, slash(vec(g, 0, 0))), scale((1j if left else -1j) / dot(r, r), slash(r))]
    M, Q = mul(*(A if left else A[::-1])), slash(p)
    i, j = max(((a, b) for a in range(4) for b in range(4)), key=lambda x: abs(Q[x[0]][x[1]]))
    lam = M[i][j] / Q[i][j]
    return lam, max(abs(M[a][b] - lam * Q[a][b]) for a in range(4) for b in range(4))


def hard(left, inner, outer):
    """Coefficient of the cut slash for the K-contracted insertions (each gluon slot divided by n.k)."""
    pm = 1.3  # cut quark (0, p^-, 0) in the collinear projection
    p = [pm / R2, 0, 0, -pm / R2]
    K = lambda g: [g / R2, 0, 0, g / R2]
    prop = lambda r: scale((1j if left else -1j) / dot(r, r), slash(r))
    c = vert(left)
    # left: the quark absorbs g, momentum upstream is p - g;  right: g flows out of the target into the
    # conjugate amplitude with the opposite sign, momentum p + g (B76)
    s = -1 if left else 1
    add = lambda *gs: [x + s * sum(K(g)[m] for g in gs) for m, x in enumerate(p)]
    A = [slash(p), scale(c / outer, slash(K(outer))), prop(add(outer)),
         scale(c / inner, slash(K(inner))), prop(add(outer, inner))]
    M = mul(*(A if left else A[::-1]))
    P = slash(p)
    i, j = max(((a, b) for a in range(4) for b in range(4)), key=lambda x: abs(P[x[0]][x[1]]))
    lam = M[i][j] / P[i][j]
    res = max(abs(M[a][b] - lam * P[a][b]) for a in range(4) for b in range(4))
    return lam, res


def rnd_color(rng):
    return [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(3)]


def main():
    rng = random.Random(94)
    print('eikonal identity, both sides, max rel. error: %.1e' % eikonal_identity(rng))
    worst = lit = resid = colour = swapped = 0.0
    for left in (True, False):
        for _ in range(100):
            g = [rng.choice((-1, 1)) * rng.uniform(0.2, 2) for _ in range(2)]
            if abs(g[0] + g[1]) < 0.1:
                continue
            T = [rnd_color(rng), rnd_color(rng)]
            tot = {k: [[0j] * 3 for _ in range(3)] for k in ('H', 'W', 'X')}
            for i, o in ((0, 1), (1, 0)):
                h, r = hard(left, g[i], g[o])
                w = pdf_rule(left, g[i], g[o], 0.0)
                worst, resid = max(worst, abs(h - w) / abs(h)), max(resid, r / abs(h))
                lit = max(lit, abs(h - pdf_rule(left, g[i], g[o], 0.0, True)) / abs(h))
                # colour (Q-FLOW): left outer.inner, right inner.outer
                c = mul(T[o], T[i]) if left else mul(T[i], T[o])
                for k, x, m in (('H', h, c), ('W', w, c), ('X', w, mul(T[i], T[o]) if left else mul(T[o], T[i]))):
                    tot[k] = [[tot[k][a][b] + x * m[a][b] for b in range(3)] for a in range(3)]
            n = max(abs(x) for r in tot['H'] for x in r)
            diff = lambda k: max(abs(tot['H'][a][b] - tot[k][a][b]) for a in range(3) for b in range(3)) / n
            colour, swapped = max(colour, diff('W')), max(swapped, diff('X'))
    print('hard part = Wilson rule (7.51), each order: %.1e (Dirac residual %.1e)' % (worst, resid))
    print('colour-ordered sum over both orders: %.1e; with reversed colour order: %.1e' % (colour, swapped))
    print('sum counted from the operator instead: max rel. mismatch %.1e' % lit)


if __name__ == '__main__':
    main()
