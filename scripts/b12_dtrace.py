#!/usr/bin/env python3
"""Check of the B12 option-(iii) constants (Agent M, 2026-12-03; DISFact/Graphs/SchemeConstants.lean).

Exact d-dimensional Dirac traces (Tr 1 = 4; contracted indices handled symbolically, so d is any
rational number) of the one-loop current-vertex graph in the handbag, light-front form, phase C.
It verifies:
  * the residue-evaluated numerator N = [8(d-2) + 4(4-d)(d-2)/(1-x)] t + 16(1-x)(d-2)
    (t = l_T^2, units Q^2 = 2, k+ = 1); at d = 4 this is Agent G's 8Q^2 (t + (1-x)Q^2);
  * the UV coefficient relative to the d-dimensional tree: (1-x) n2 / tree_d = 2(1-x) + (4-d);
  * the same ratio for an off-shell collinear target leg (k- != 0).
Run: python3 -I scripts/b12_dtrace.py   (pure Python, no dependencies)
"""
from fractions import Fraction as Fr

def trace_terms(items):
    # returns list of (sign, [pairs]) for Tr[items]/4
    if not items:
        return [(1, [])]
    a, rest = items[0], items[1:]
    out = []
    for j, b in enumerate(rest):
        sign = 1 if j % 2 == 0 else -1
        sub = rest[:j] + rest[j+1:]
        for s, ps in trace_terms(sub):
            out.append((sign * s, [(a, b)] + ps))
    return out

def real_dot(a, b, t):
    return a[0]*b[1] + a[1]*b[0] - a[2]*b[2]*t

def evaluate(items, d, t):
    total = Fr(0)
    for s, pairs in trace_terms(items):
        pairs = list(pairs)
        coef = Fr(s)
        while True:
            formal = None
            for (u, v) in pairs:
                if isinstance(u, str): formal = u; break
                if isinstance(v, str): formal = v; break
            if formal is None: break
            idx = [i for i, (u, v) in enumerate(pairs) if u == formal or v == formal]
            if len(idx) == 1:
                coef *= d; pairs.pop(idx[0]); continue
            i1, i2 = idx
            p1, p2 = pairs[i1], pairs[i2]
            x1 = p1[1] if p1[0] == formal else p1[0]
            x2 = p2[1] if p2[0] == formal else p2[0]
            pairs = [p for i, p in enumerate(pairs) if i not in (i1, i2)] + [(x1, x2)]
        for (u, v) in pairs:
            coef *= real_dot(u, v, t)
        total += coef
    return 4 * total

def solve(ts, vals):
    n = len(ts); A = [[t**j for j in range(n)] + [v] for t, v in zip(ts, vals)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]; A[r] = [a - f*b for a, b in zip(A[r], A[i])]
    return [A[i][n] / A[i][i] for i in range(n)]

def vertex_coeffs(x, d, km=Fr(0)):
    """t-polynomial coefficients of N_tr = -Tr[K f (K-l) e (k-l) f k e] at the k-l pole."""
    k = (Fr(1), km, Fr(0)); K = (Fr(0), 1 + km, Fr(0))
    def N(t):
        lm = km - t / (2 * (1 - x))
        A = (K[0] - x, K[1] - lm, Fr(-1)); B = (k[0] - x, k[1] - lm, Fr(-1))
        return -evaluate([K, 'f', A, 'e', B, 'f', k, 'e'], d, t)
    ts = [Fr(i) for i in range(5)]
    tree = -evaluate([K, 'e', k, 'e'], d, Fr(0))
    return solve(ts, [N(t) for t in ts]), tree

if __name__ == '__main__':
    for km in [Fr(0), Fr(-1, 3), Fr(2)]:
        for d in [Fr(4), Fr(3), Fr(7, 2), Fr(19, 5)]:
            for x in [Fr(1, 5), Fr(1, 2), Fr(5, 6)]:
                c, tree = vertex_coeffs(x, d, km)
                assert c[2] == c[3] == c[4] == 0
                assert (1 - x) * c[1] / tree == 2 * (1 - x) + (4 - d)
                if km == 0:
                    assert tree == 4 * (d - 2)
                    assert c[1] == 8*(d-2) + 4*(4-d)*(d-2)/(1-x)
                    assert c[0] == 16*(1-x)*(d-2)
    print("OK: vertex UV ratio 2(1-x) + (4-d); integral over x = 1 + 2 eps")
