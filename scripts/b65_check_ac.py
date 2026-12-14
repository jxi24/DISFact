#!/usr/bin/env python3
"""B65 check of option (a)+(c). Run python3 -B scripts/b65_check_ac.py (SymPy).

(a): approxTerm keeps uvSub (as on main). (c): [RG.5] restricted so that target-leg
self-energies (and quark counterterm insertions on target legs) lie in A.
Same witness, conventions and stripped factors as scripts/b65_check.py.
1. regions of V, S, the V real cut, the target-leg ctQuark graph and real emission,
   with [RG.5] and with the extra clause (c);
2. large-l_T coefficients (lam^0, lam^-1, lam^-2) of the surviving uvSub terms as
   functions of p = l+, angular average of A0 = lam^-2 coefficient, p -> 0 behaviour
   and l+ integrals (pole coefficients of the 1/eps after int dl+).
"""
import itertools
from contextlib import redirect_stdout
from io import StringIO

import sympy as sp

with redirect_stdout(StringIO()):
    import b65_check as B
from b62_region_poles import c, s, u, eta
th = sp.Symbol('th', real=True)
def avg(e):
    return sp.simplify(sp.integrate(sp.expand_trig(e.subs({c: sp.cos(th), s: sp.sin(th)})), (th, 0, 2*sp.pi))/(2*sp.pi))


# ---------------------------------------------------------------- 1. regions
def regions(kind, side, lines, cut, clause_c):
    """kind: 'T' target, 'p' photon, 'v'/'x' QCD / ct vertex; lines (a, b, field)."""
    V = list(kind)
    def conn(X, L):
        X = set(X)
        if not X: return False
        seen = {min(X)}; ch = True
        while ch:
            ch = False
            for (a, b, f) in L:
                if a in X and b in X and (a in seen) != (b in seen): seen |= {a, b}; ch = True
        return seen == X
    out = []
    others = [v for v in V if kind[v] in 'vx']
    for r in range(len(others) + 1):
        for S in itertools.combinations(others, r):
            A = {'t'} | set(S); H = set(V) - A
            if not conn(A, lines) or not conn(H, lines): continue
            ok = True
            for sd in 'LR':
                att = [l for l in lines if (l[0] in A) != (l[1] in A)
                       and side[l[1] if l[0] in A else l[0]] == sd]
                qs = [l for l in att if l[2] == 'q']
                if not att or len(qs) > 1 or any(frozenset(l[:2]) in cut for l in qs): ok = False
            if ok and clause_c:
                # (c): no uncut H-internal line e whose removal splits off a part W of H
                # with no photon vertex and no cut line leaving W.
                for e in lines:
                    if e[0] in A or e[1] in A or frozenset(e[:2]) in cut: continue
                    rest = [l for l in lines if l is not e]
                    for end in e[:2]:
                        W = {end}; ch = True
                        while ch:
                            ch = False
                            for (a, b, f) in rest:
                                if a in H and b in H and (a in W) != (b in W): W |= {a, b}; ch = True
                        if e[0] in W and e[1] in W: continue      # not a bridge of H
                        photon = any(kind[w] == 'p' for w in W)
                        cutout = any(frozenset(l[:2]) in cut and ((l[0] in W) != (l[1] in W))
                                     for l in lines)
                        if not photon and not cutout: ok = False
            if ok: out.append(''.join(sorted(A - {'t'})) or '-')
    return out

graphs = {
    'V (virtual cut)': (dict(t='T', a='v', gL='p', b='v', gR='p'), dict(a='L', gL='L', b='L', gR='R'),
        [('t','a','q'), ('a','gL','q'), ('a','b','g'), ('gL','b','q'), ('b','gR','q'), ('gR','t','q')],
        {frozenset(('b','gR'))}),
    'V (real cut)': (dict(t='T', a='v', gL='p', b='v', gR='p'), dict(a='L', gL='L', b='R', gR='R'),
        [('t','a','q'), ('a','gL','q'), ('a','b','g'), ('gL','b','q'), ('b','gR','q'), ('gR','t','q')],
        {frozenset(('a','b')), frozenset(('gL','b'))}),
    'S': (dict(t='T', c='v', d='v', gL='p', gR='p'), dict(c='L', d='L', gL='L', gR='R'),
        [('t','c','q'), ('c','d','q'), ('c','d','g'), ('d','gL','q'), ('gL','gR','q'), ('gR','t','q')],
        {frozenset(('gL','gR'))}),
    'S_ct (ctQuark on leg)': (dict(t='T', x='x', gL='p', gR='p'), dict(x='L', gL='L', gR='R'),
        [('t','x','q'), ('x','gL','q'), ('gL','gR','q'), ('gR','t','q')], {frozenset(('gL','gR'))}),
    'real emission (RG.ex2)': (dict(t='T', a='v', gL='p', b='v', gR='p'), dict(a='L', gL='L', b='R', gR='R'),
        [('t','a','q'), ('a','gL','q'), ('a','b','g'), ('gL','gR','q'), ('gR','b','q'), ('b','t','q')],
        {frozenset(('a','b')), frozenset(('gL','gR'))}),
}
print('1. regions, A minus target  ([RG.5] | [RG.5]+(c)):')
for name, g in graphs.items():
    r5, rc = regions(*g, False), regions(*g, True)
    print(f'   {name:24s} {r5} | {rc}', '' if '-' in rc or not rc else '  <- {T} not a region: [RG.T8] fails')

# ---------------------------------------------------------------- 2. uvSub terms
p = sp.Symbol('p', positive=True)
born = B.born
def A(graph, idx):
    res = B.upper_residue(graph, idx, p)
    sing = sp.cancel(sp.I*eta*res).subs(eta, 0)
    assert sing == 0, (graph, idx)
    tri = B.ray_series(sp.cancel(res).subs(eta, 0))
    return [sp.factor(avg(sp.cancel(t))) for t in tri]

base = {'V': A('V', ()), 'S': A('S', ())}
for n, t in base.items():
    print(f'   base {n}: A0(p) = {t[2]}, int_0^1 = {sp.integrate(t[2], (p, 0, 1))}')
terms = {'T0V': A('V', (0,)), 'T1V': A('V', (1,)), 'T0T1V': A('V', (0, 1)), 'T2S': A('S', (2,))}
print('2. F1 projected Born B^ =', born, '; khat+ = 1, mapped k = (1,', B.kminus, ', 1/3, 0)')
for n, t in terms.items():
    a0 = t[2]
    print(f'   {n:6s} [lam^0, lam^-1, <lam^-2> = A0(p)] = {t[0]}, {t[1]}, {a0};  lim p A0 = {sp.limit(p*a0, p, 0)}')
sign = {'T0V': -1, 'T1V': -1, 'T0T1V': 1, 'T2S': -1}
pair = sp.simplify(terms['T0V'][2] + terms['T2S'][2])
iT0, iT2 = (sp.integrate(terms[n][2], (p, 0, 1)) for n in ('T0V', 'T2S'))
print('   int_0^1 A0: T0V =', sp.nsimplify(iT0), '(B^/2 =', born/2, '), T2S =', sp.nsimplify(iT2),
      '; sum =', sp.simplify(iT0 + iT2))
resid = sp.factor(-terms['T1V'][2] + terms['T0T1V'][2])
print('   residual -T1V + T0T1V: A0(p) =', resid, '; lim p A0 =', sp.limit(p*resid, p, 0))
reg = sp.factor(resid - sp.limit(p*resid, p, 0)/p)
print('   int_0^1 of (residual - (lim p A0)/p) =', sp.nsimplify(sp.integrate(reg, (p, 0, 1))))
tot = sp.factor(sum(sign[n]*terms[n][2] for n in terms))
print('   all region uvSub terms, -T0V-T1V+T0T1V-T2S: lim p A0 =', sp.limit(p*tot, p, 0))

# ---------------------------------------------------------------- 3. endpoints at fixed lam = 1/u (4-d, eta = 0)
print('3. endpoint limits at fixed lam (stripped phases; physical V = -stripped, S = +stripped):')
for g, idx, n in [('V', (1,), 'T1V'), ('V', (0, 1), 'T0T1V'), ('S', (), 'S'), ('S', (2,), 'T2S')]:
    F = sp.cancel(B.upper_residue(g, idx, p).subs(eta, 0))
    lo = avg(sp.factor(sp.limit(p*F, p, 0)))
    hi = avg(sp.factor(sp.limit((1 - p)*F, p, 1)))
    print(f'   {n:6s} <lim_(p->0) p F> = {lo},  <lim_(p->1) (1-p) F> = {hi}')

# ---------------------------------------------------------------- 4. T0 after T1 with a single pair factor
# T1V evaluated with the collinear factor at khat (k re-projected, one pair projection at a):
# what T0 T1 V would be if the nested approximation only re-projected k.
mapped0 = B.mapped
B.mapped = B.hat
F1hat = sp.cancel(B.upper_residue('V', (1,), p).subs(eta, 0))
B.mapped = mapped0
t1hat = [sp.factor(avg(x)) for x in B.ray_series(F1hat)]
print('4. T1V at khat (single pair): A0(p) =', t1hat[2], '; <lim p F> =', avg(sp.factor(sp.limit(p*F1hat, p, 0))),
      '; A0 minus T1V A0 =', sp.simplify(t1hat[2] - terms['T1V'][2]))
