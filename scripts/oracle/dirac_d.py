"""Exact d-dimensional Dirac traces (oracle for the Lean graph values; tests only).

Conventions (NOTES/questions.md Q2): {gamma^mu, gamma^nu} = 2 g^{mu nu}, g^mu_mu = d,
tr 1 = 4 for all d, no gamma_5.

A gamma string is a tuple of tokens: a vector name (str, e.g. 'k') stands for a slashed momentum,
and ('i', name) stands for gamma^name. A Lorentz index occurring twice is contracted. Linear
combinations are dicts {string: sympy coefficient}.

    from dirac_d import trace, d
    trace(['k', ('i','mu'), 'p', ('i','mu')])      # -> -(d-2)*4*dot(k,p)
Vectors may be linear combinations: pass {'K': 1, 'l': -1} and it is expanded.
"""
from functools import lru_cache
import itertools
import sympy as sp

d = sp.Symbol('d')
_dots = {}


def dot(a, b):
    a, b = sorted((a, b))
    key = (a, b)
    if key not in _dots:
        _dots[key] = sp.Symbol(f'{a}.{b}')
    return _dots[key]


def _is_idx(t):
    return isinstance(t, tuple) and t[0] == 'i'


def _expand(tokens):
    """Expand linear-combination vectors {name: coeff} into a dict of strings."""
    out = {(): sp.Integer(1)}
    for t in tokens:
        new = {}
        opts = t.items() if isinstance(t, dict) else [(t, 1)]
        for s, c in out.items():
            for name, cc in opts:
                key = s + (name,)
                new[key] = new.get(key, 0) + c * cc
        out = new
    return out


def _add(acc, s, c):
    if c != 0:
        acc[s] = acc.get(s, 0) + c


def _contract_once(s):
    """Contract the innermost repeated index pair of string s. Returns dict or None."""
    pos = {}
    best = None
    for i, t in enumerate(s):
        if _is_idx(t):
            if t in pos:
                p = pos[t]
                if best is None or i - p < best[1] - best[0]:
                    best = (p, i)
            else:
                pos[t] = i
    if best is None:
        return None
    p, q = best
    pre, inner, post = s[:p], s[p + 1:q], s[q + 1:]
    res = {}
    for t, c in _sandwich(inner).items():
        _add(res, pre + t + post, c)
    return res


@lru_cache(maxsize=None)
def _sandwich(inner):
    """gamma^mu inner gamma_mu (inner has no copy of mu) as dict of strings."""
    if len(inner) == 0:
        return {(): d}
    *sp_, a = inner
    sp_ = tuple(sp_)
    res = {}
    # gamma^mu S' a gamma_mu = 2 a S' - (gamma^mu S' gamma_mu) a
    _add(res, (a,) + sp_, sp.Integer(2))
    for t, c in _sandwich(sp_).items():
        _add(res, t + (a,), -c)
    return res


def _contract_all(lin):
    lin = dict(lin)
    changed = True
    while changed:
        changed = False
        new = {}
        for s, c in lin.items():
            r = _contract_once(s)
            if r is None:
                _add(new, s, c)
            else:
                changed = True
                for t, cc in r.items():
                    _add(new, t, c * cc)
        lin = new
    return lin


@lru_cache(maxsize=None)
def _trace_vec(s):
    n = len(s)
    if n == 0:
        return sp.Integer(4)
    if n % 2:
        return sp.Integer(0)
    a = s[0]
    tot = sp.Integer(0)
    for j in range(1, n):
        sign = 1 if j % 2 == 1 else -1
        b = s[j]
        if _is_idx(a) or _is_idx(b):
            raise ValueError('free index left in trace')
        tot += sign * dot(a, b) * _trace_vec(s[1:j] + s[j + 1:])
    return tot


def trace(tokens):
    lin = _expand(tokens)
    lin = _contract_all(lin)
    return sp.expand(sum(c * _trace_vec(s) for s, c in lin.items()))


if __name__ == '__main__':
    # self-tests
    assert sp.simplify(trace([('i', 'm'), ('i', 'm')]) - 4 * d) == 0
    assert sp.simplify(trace(['k', ('i', 'm'), 'p', ('i', 'm')]) + 4 * (d - 2) * dot('k', 'p')) == 0
    t = trace(['a', 'b', 'c', 'e'])
    assert sp.simplify(t - 4 * (dot('a', 'b') * dot('c', 'e') - dot('a', 'c') * dot('b', 'e')
                                 + dot('a', 'e') * dot('b', 'c'))) == 0
    # gamma^m a b c gamma_m = -2 c b a + (4-d) a b c, check inside a trace with e
    lhs = trace(['e', ('i', 'm'), 'a', 'b', 'c', ('i', 'm')])
    rhs = -2 * trace(['e', 'c', 'b', 'a']) + (4 - d) * trace(['e', 'a', 'b', 'c'])
    assert sp.simplify(lhs - rhs) == 0
    print('dirac_d self-tests passed')
