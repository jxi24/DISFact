#!/usr/bin/env python3
"""B65 combined check of the lead decision (n) + (c). Run python3 -B scripts/b65_check_nc.py (SymPy).

(n): a nested approximation T0 after T1 re-projects k to khat with a single pair projection at a
     (T0T1V = T1V evaluated with the collinear factor at khat, b65_check_ac section 4).
(c): [RG.5] + clause (c): the self-energy graph S keeps only the region {t,c,d}.
(a): every region term keeps its uvSub list (UV ray coefficients lam^0, lam^-1, lam^-2 subtracted).
Witness, normalization, upper residue and stripped factors as in b65_check.py; physical signs
(V = -stripped, S = +stripped). k = 2 (one loop, both sides; the right mirrors are the same).
Checks, per graph G in {V, S}, for the remainder R_G = sum over the region terms of sign * term:
 1. regions under (c), 2. no 1/(i eta) in any term, 3. pointwise (in c, u) l+ endpoint limits
 of R_G and of its summed UV coefficients C_j, 4. UV pole coefficients int_0^1 <A0> pair and the
 p3 total is finite (here: zero).
"""
from contextlib import redirect_stdout
from io import StringIO

import sympy as sp

with redirect_stdout(StringIO()):
    import b65_check as B
    import b65_check_ac as AC

p = sp.Symbol('p', positive=True)
u, c, eta = B.u, B.c, B.eta
ok = True


def check(cond, msg):
    global ok
    ok = ok and bool(cond)
    print(('   ok  ' if cond else '   FAIL ') + msg)


def term(graph, idx, nested_n=False):
    """Physical-sign upper residue at eta -> 0; asserts no 1/(i eta) part."""
    old = B.mapped
    if nested_n:
        B.mapped = B.hat          # (n): k re-projected, single pair projection at a
    try:
        res = B.upper_residue(graph, idx, p)
    finally:
        B.mapped = old
    sing = sp.cancel(sp.I*eta*res).subs(eta, 0)
    sign = -1 if graph == 'V' else 1
    return sing == 0, sp.cancel(sign*sp.cancel(res).subs(eta, 0))


def endpoint(X, pt):
    """lim_{p->pt} (p-pt) X for a rational X; 'pole>=2' if the pole is of higher order."""
    num, den = sp.fraction(sp.cancel(sp.together(X*(p - pt))))
    if sp.simplify(den.subs(p, pt)) == 0:
        return 'pole>=2'
    return sp.simplify(num.subs(p, pt)/den.subs(p, pt))


print('1. regions with clause (c):')
for name in ('V (virtual cut)', 'S'):
    print(f'   {name}: {AC.regions(*AC.graphs[name], True)}')
check(AC.regions(*AC.graphs['V (virtual cut)'], True) == ['-', 'a'], 'V keeps {T}, {T,a}')
check(AC.regions(*AC.graphs['S'], True) == ['cd'], 'S keeps only {T,c,d}')

remainders = {
    'V': [('V', (), False, 1), ('T0V', (0,), False, -1), ('T1V', (1,), False, -1), ('T0T1V(n)', (1,), True, 1)],
    'S': [('S', (), False, 1), ('T2S', (2,), False, -1)],
}
allpoles = {}
for G, rows in remainders.items():
    print(f'2.-4. graph {G}: R = ' + ' '.join(f"{'+' if s > 0 else '-'}{n}" for n, _, _, s in rows))
    R, C, poles = 0, [0, 0, 0], {}
    for n, idx, nest, s in rows:
        fin, F = term(G, idx, nest)
        check(fin, f'{n}: no 1/(i eta) term')
        a = B.ray_series(F)
        R += s*F
        C = [C[j] + s*a[j] for j in range(3)]
        poles[n] = sp.factor(s*AC.avg(a[2]))   # signed <A0>(p), integrated below
    C = [sp.factor(sp.cancel(x)) for x in C]
    print(f'   summed UV coefficients [lam^0, lam^-1, lam^-2] = {C}')
    for X, lab in [(R, 'R'), *[(C[j], f'C_{j}') for j in range(3)]]:
        lo, hi = endpoint(X, 0), endpoint(X, 1)
        check(lo == 0 and hi == 0, f'{lab}: lim_(p->0) p X = {lo}, lim_(p->1) (1-p) X = {hi}')
    print(f'   signed <A0>(p): {poles}')
    allpoles.update(poles)
I = lambda *ns: sp.simplify(sp.integrate(sp.cancel(sum(allpoles[n] for n in ns)), (p, 0, 1)))
check(sp.cancel(allpoles['T1V'] + allpoles['T0T1V(n)']) == 0, '-T1V + T0T1V(n): <A0> cancels pointwise in p')
check(I('V', 'S') == 0, f"base pair V + S: int = {I('V', 'S')}")
check(I('T0V', 'T2S') == 0, f"pair T0V + T2S: int = {I('T0V', 'T2S')}")
tot = I(*allpoles)
check(tot == 0, f'p3 total UV pole of the region uvSub terms (V + S remainders) = {tot}')
print('VERDICT:', 'PASS' if ok else 'FAIL')
