"""B103, rung N1e: exact l^- integrals of the UV coefficients of the vertex loop, monomial by monomial (xi = 1).

Lines 0: l, 1: k - l, 2: p - l (p = k + q), plus momenta routed as in B103 (A-4d): fixed l^-, the l^+ integral by its lone
pole, l_T = (v, l_eps), |v|^2 = w^2 t, l_eps^2 = (1 - w^2) t (so sigma = 1 - w^2), average over the angle of v.
For N = L1^a L2^b (a, b in +, -, 1, 2) and N = l_eps^2 the script computes the t^{-1} coefficient A(l^-; w) exactly
(rational arithmetic) and prints int dl^- A / (-2 pi i): it must not depend on the outer momenta.
It is a model of the loop only: not the Lean evaluator, no T, no trace.
"""
import sympy as sp

x, w, s, c, n = sp.symbols('x w s c n')          # x = l^-, (c, n) = unit vector, s = t^{-1/2}
Q = sp.Rational
WT = {'+': 2, '-': 0, '1': 1, '2': 1}


def average(e):
    """Average of a polynomial in (c, n) over the circle."""
    r = 0
    for (i, j), k in sp.Poly(sp.expand(e), c, n).terms():
        if i % 2 == 0 and j % 2 == 0:
            r += k * sp.factorial2(i - 1) * sp.factorial2(j - 1) / sp.factorial2(i + j)
    return r


def trunc(e, m):
    e = sp.expand(e)
    return sum(e.coeff(s, i) * s**i for i in range(m + 1))


def coeff(ext, a, b, r, mu):
    """t^{-1} coefficient of int dl^+ N / (D0 D1 D2) / (-2 pi i), r the line alone on its side."""
    P = [(0, 0, 0)] + ext                         # (plus, T1, T2) of each line
    order = 0 if a == 'e' else WT[a] + WT[b] - 2
    if order < 0:
        return sp.Integer(0)

    def m2(j):                                    # |P_j - v|^2 + l_eps^2 in units of t
        return 1 - 2*s*w*(c*P[j][1] + n*P[j][2]) + s**2*(P[j][1]**2 + P[j][2]**2)

    def plus(j):
        return m2(r)/(2*mu[r]) + s**2*(P[j][0] - P[r][0])

    def comp(j, a):
        return {'+': plus(j), '-': mu[j], '1': s*P[j][1] - w*c, '2': s*P[j][2] - w*n}[a]
    N = 1 - w**2 if a == 'e' else trunc(comp(1, a)*comp(2, b), order)
    for j in range(3):
        if j != r:
            D = sp.expand(2*mu[j]*plus(j) - m2(j))
            d0 = sp.cancel(D.coeff(s, 0))
            y = sum(sp.cancel(D.coeff(s, i)/d0)*s**i for i in (1, 2))
            N = trunc(N*(1 - y + y**2)/d0, order)
    return average(sp.expand(N).coeff(s, order))


def run(ext, km, pm, a, b, absval=False):
    m = [0, km, pm]
    pts = sorted(m)
    tot, tabs = 0, 0.0
    for lo, hi in zip(pts, pts[1:]):
        mid = (lo + hi)/2
        pos = [j for j in range(3) if m[j] > mid]
        r = pos[0] if len(pos) == 1 else [j for j in range(3) if j not in pos][0]
        f = coeff(ext, a, b, r, [mj - x for mj in m])
        f = sp.cancel(f/(2*(m[r] - x)*(1 if m[r] > mid else -1)))
        tot += sp.integrate(sp.apart(f, x), (x, lo, hi))
        if absval:
            g = sp.lambdify(x, f.subs(w, 1))
            h = float(hi - lo)/2000
            tabs += sum(abs(g(float(lo) + (i + .5)*h)) for i in range(2000))*h
    return sp.expand(sp.simplify(tot)), tabs


E1 = [(Q(1, 3), Q(2, 5), Q(-1, 7)), (Q(-3, 4), Q(1, 2), Q(5, 6))]
E2 = [(Q(-5, 2), Q(3), Q(1, 9)), (Q(7, 5), Q(-2, 3), Q(4))]
CASES = [(E1, Q(1, 2), Q(7, 3)), (E2, Q(1, 2), Q(7, 3)), (E1, Q(-3, 4), Q(5, 3)), (E2, Q(-3, 4), Q(5, 3)),
         (E1, Q(-9, 4), Q(-1, 3)), (E2, Q(1, 1000), Q(2)), (E2, Q(-2), Q(1, 1000)), (E2, Q(5, 2), Q(1, 4))]
if __name__ == '__main__':
    ok = True
    for a, b in [('e', 'e')] + [(a, b) for a in '+-12' for b in '+-12']:
        v = [run(*C, a, b)[0] for C in CASES]
        same = all(sp.expand(y - v[0]) == 0 for y in v)
        ok &= same
        print(a + b, 'same for all 8 outer points:', same, ' values:', v if not same else v[0], flush=True)
    print('ALL CONSTANT:', ok)
    for km in (Q(1, 10), Q(1, 100), Q(1, 1000)):
        print('k^- =', km, ' int |A| :', {p: float('%.4g' % run(E2, km, Q(2), *p, absval=True)[1]) for p in ('++', '+1', '+-', '11')})
