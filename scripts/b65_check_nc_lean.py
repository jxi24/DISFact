#!/usr/bin/env python3
"""B65 (n)+(c) check with Lean's projection position. Run python3 -B scripts/b65_check_nc_lean.py (SymPy).

Same as b65_check_nc.py, except the nested term T0T1V(n). b65_check_nc.py modelled it as T1V with the
collinear factor at khat and the single pair projection at a ([GE.E10c] on the A1 = {t,a} ends). In Lean
([RG.11.d8] approxTerm A1 t0 with t0 a term of approxTerm A0 base, A0 = {t}), [RG.11.d7] addPair keeps the
earlier projection p0 at the A0 = {t} attachments and adds none; approxTerm A1 only re-projects momenta
(k -> khat, the A1-H line y gets lhat) and marks the A1 gluon a K-gluon (H end slash(l)/l+, A end gamma+,
as in b65_check.upper_residue for T1). So in T0T1V(Lean) the quark line X = khat - l between a and the
photon vertex stays inside the Dirac chain, and the single projection is the target row:
    tr[ right Khat slash(l) y left X gamma+ gamma-/2 ] / (l+ den(y)),   y = Khat - lhat, k = khat.
Checks as in b65_check_nc.py, plus a comparison of T0T1V(Lean) with T0T1V(script).
"""
from contextlib import redirect_stdout
from io import StringIO

import sympy as sp

with redirect_stdout(StringIO()):
    import b65_check as B
    import b65_check_ac as AC

p = sp.Symbol('p', positive=True)
u, c, s, eta = B.u, B.c, B.s, B.eta
ok = True


def check(cond, msg):
    global ok
    ok = ok and bool(cond)
    print(('   ok  ' if cond else '   FAIL ') + msg)


def lean_t0t1v(plus):
    """Upper residue of T0T1V with Lean's single projection p0 at the target attachments."""
    outer = B.hat
    slope = -2*(outer[0]-plus)
    pole = outer[1] - (outer[2]**2 - 2*outer[2]*c/u + u**-2 - sp.I*eta)/(2*(outer[0]-plus))
    loop = (plus, pole, c/u, s/u)
    X = B.sub(outer, loop)
    propagator = B.sl(X)/slope
    y = B.sub(B.Khat, (plus, 0, 0, 0))
    result = 0
    for weight, left, right in B.photons:
        hard = right*B.sl(B.Khat)*B.sl(loop)*B.sl(y)*left*propagator*B.gp/(plus*B.den(y))
        result += weight*B.contract(hard, [], B.target_row)
    return sp.cancel(result/B.den(loop)).subs(s**2, 1-c**2)


def term(graph, idx, nested=None):
    """Physical-sign upper residue at eta -> 0; asserts no 1/(i eta) part."""
    old = B.mapped
    try:
        if nested == 'script':
            B.mapped = B.hat
            res = B.upper_residue(graph, idx, p)
        elif nested == 'lean':
            res = lean_t0t1v(p)
        else:
            res = B.upper_residue(graph, idx, p)
    finally:
        B.mapped = old
    sing = sp.cancel(sp.I*eta*res).subs(eta, 0)
    sign = -1 if graph == 'V' else 1
    return sing == 0, sp.cancel(sign*sp.cancel(res).subs(eta, 0))


def endpoint(X, pt):
    num, den = sp.fraction(sp.cancel(sp.together(X*(p - pt))))
    if sp.simplify(den.subs(p, pt)) == 0:
        return 'pole>=2'
    return sp.simplify(num.subs(p, pt)/den.subs(p, pt))


print('1. regions with clause (c):')
check(AC.regions(*AC.graphs['V (virtual cut)'], True) == ['-', 'a'], 'V keeps {T}, {T,a}')
check(AC.regions(*AC.graphs['S'], True) == ['cd'], 'S keeps only {T,c,d}')

_, Fs = term('V', (1,), 'script')
_, Fl = term('V', (1,), 'lean')
diff = sp.factor(sp.cancel(Fl - Fs))
print(f'0. T0T1V(Lean) - T0T1V(script) = {diff}')
print(f'   UV coefficients of the difference [u^0,u^1,u^2] = {B.ray_series(diff)}')

remainders = {
    'V': [('V', (), None, 1), ('T0V', (0,), None, -1), ('T1V', (1,), None, -1), ('T0T1V(Lean)', (1,), 'lean', 1)],
    'S': [('S', (), None, 1), ('T2S', (2,), None, -1)],
}
allpoles = {}
for G, rows in remainders.items():
    print(f'2.-4. graph {G}: R = ' + ' '.join(f"{'+' if sg > 0 else '-'}{n}" for n, _, _, sg in rows))
    R, C, poles = 0, [0, 0, 0], {}
    for n, idx, nest, sg in rows:
        fin, F = term(G, idx, nest)
        check(fin, f'{n}: no 1/(i eta) term')
        a = B.ray_series(F)
        R += sg*F
        C = [C[j] + sg*a[j] for j in range(3)]
        poles[n] = sp.factor(sg*AC.avg(a[2]))
    C = [sp.factor(sp.cancel(x)) for x in C]
    print(f'   summed UV coefficients [lam^0, lam^-1, lam^-2] = {C}')
    for X, lab in [(R, 'R'), *[(C[j], f'C_{j}') for j in range(3)]]:
        lo, hi = endpoint(X, 0), endpoint(X, 1)
        check(lo == 0 and hi == 0, f'{lab}: lim_(p->0) p X = {lo}, lim_(p->1) (1-p) X = {hi}')
    print(f'   signed <A0>(p): {poles}')
    allpoles.update(poles)
I = lambda *ns: sp.simplify(sp.integrate(sp.cancel(sum(allpoles[n] for n in ns)), (p, 0, 1)))
check(sp.cancel(allpoles['T1V'] + allpoles['T0T1V(Lean)']) == 0, '-T1V + T0T1V(Lean): <A0> cancels pointwise in p')
check(I('V', 'S') == 0, f"base pair V + S: int = {I('V', 'S')}")
check(I('T0V', 'T2S') == 0, f"pair T0V + T2S: int = {I('T0V', 'T2S')}")
tot = I(*allpoles)
check(tot == 0, f'p3 total UV pole of the region uvSub terms (V + S remainders) = {tot}')
print('VERDICT:', 'PASS' if ok else 'FAIL')
