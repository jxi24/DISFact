#!/usr/bin/env python3
"""[B136], option (A): test of the proposed [GE.E29n] for real cuts with l_T in the hard cut line.  numpy only, about 1 min.
Run: OMP_NUM_THREADS=2 python3 -I scripts/b136_jump_check.py          Notes: NOTES/study-b136-definition.md
0. Which k = 2 region terms (T_A and nested T_A T_B) have l_T in the hard cut line: the condition of the new branch, on random
   labellings (routing of b94_item4_routing.py, projection [RG.11.d5]).  Compared with the naive condition from loopCoeff.
1. The integral over (v, rho) in R^2 x (0, oo) with weight sphereArea(-2 eps) rho^(-2 eps - 1) equals the radial form in l_T^2.
2. The hard factor of each real graph is not 0 at the edge xi = 1 (proviso of region_eq_zero_of_jump).
3. Region term at finite eta by the new definition (l_T inside at fixed (k^-, k_T) and l^+, then l^+, then (k^-, k_T)) against
   int dz/z K_eps(z) f(x/z) from the partonic side, for a density that jumps at xi = 1 and for a Hoelder density with a kink.
Not run: Lean, colour (C_F divided out), labelling factors, complex eps, antiquarks.  Exits 1 if a check fails.
"""
import math, os, random, sys
from collections import Counter
from fractions import Fraction as Fr
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
def load(name, tail):
    src = open(os.path.join(here, name)).read().rstrip(); assert tail in src
    env = {'__file__': os.path.join(here, name), '__name__': 'loaded'}
    exec(compile(src[:src.rindex(tail)], name, 'exec'), env); return env
R94, SB = load('b94_item4_routing.py', '\nmain()'), load('study_b_region_kernel.py', "\nif __name__ == '__main__':")
V, A, dotter, proj, real_profile = (SB[k] for k in ('V', 'A', 'dotter', 'proj', 'real_profile'))
PI, G, x, Q, Pp, m, qm, W = (SB[k] for k in ('PI', 'G', 'x', 'Q', 'Pp', 'm', 'qm', 'W'))
def ftrace(word, d, dot):                                               # trace of p4_k2_end_to_end.py in floating point
    pairs = [(j - i, i, j) for i, a in enumerate(word) if a[0] == 'i' for j in range(i + 1, len(word)) if word[j] == a]
    if pairs:
        _, i, j = min(pairs); a, b = word[i], word[i + 1]
        if j == i + 1: return d * ftrace(word[:i] + word[j + 1:], d, dot)
        t = word[:i] + word[i + 2:]
        return 2 * ftrace(t[:j - 2] + [b] + t[j - 1:], d, dot) - ftrace(word[:i] + [b, a] + word[i + 2:], d, dot)
    if not word: return 4.0
    if len(word) % 2: return 0.0
    return sum((-1.0) ** (j - 1) * dot(word[0][1], word[j][1]) * ftrace(word[1:j] + word[j + 1:], d, dot) for j in range(1, len(word)))
SB['trace'] = ftrace                                                    # used by proj; real_profile keeps the exact one
FAIL = []
def check(ok, what):
    if not ok: FAIL.append(what); print('   FAILED:', what)

# ---------- 0. classification
def hard_dir(g, L):
    n = g.loops; e = lambda j: [int(i == j) for i in range(n)]
    c = [e(j) for j in range(n)] + [[a + s * b for a, b in zip(e(j), e(k))] for j in range(n) for k in range(j + 1, n) for s in (-1, 1)]
    return [v for v in c if all(sum(a * b for a, b in zip(L[h], v)) == 0 for h in range(g.nH) if g.kind[g.vtx[h]] == 'T')]

def classify(labels=60):
    rng = random.Random(136); print('0. k = 2 region terms with one hard loop: l_T in the hard cut line (new branch), or not (unchanged)')
    for name, g0 in R94['DIS'].items():
        res, naive = Counter(), Counter()
        for _ in range(labels):
            g = g0.relabel(rng)
            for s in R94['cuts'](g, False):
                if R94['excluded'](g, s): continue
                ch, L = R94['routing'](g, s, 'new'); cs = hard_dir(g, L)
                if len(cs) != 1: continue
                reps, h = R94['hard_cut'](g, s, ch, L); regs = [frozenset(a) for a in R94['regions'](g, s)]
                chains = [(a,) for a in regs] + [(a, b) for a in regs for b in regs if a < b]
                for c in chains:
                    nm = ''.join('T_{' + ','.join(sorted('T' if g.kind[v] == 'T' else f'v{g.vname[v]}' for v in a)) + '}' for a in c)
                    key = (nm, 'real' if len(reps) > 1 else 'virtual')
                    if h is None: res[key + ('no hard cut line',)] += 1; continue
                    proj_ = set()
                    for a in c:                                         # [RG.11.d5]: only lines with both ends outside a
                        if g.vtx[h] in a or g.vtx[g.pair[h]] in a: continue
                        proj_ |= {j for j in range(g.loops) if any(L[e][j] for e in range(g.nH) if g.vtx[e] not in a and g.vtx[g.pair[e]] in a)}
                    lt = sum(L[h][j] * cs[0][j] for j in range(g.loops) if j not in proj_)
                    res[key + ('l_T' if lt else 'no l_T',)] += 1
                    if (sum(p * q for p, q in zip(L[h], cs[0])) != 0) != (lt != 0): naive[key] += 1
        if not res: continue
        print(f'   {name}')
        for (nm, cut, r), n in sorted(res.items()):
            print(f'      {nm:24s} {cut:8s} {r:17s} ({n} labelled terms)' + ('   loopCoeff test differs' if naive[(nm, cut)] else ''))
        if name.startswith('gluon channel'):
            one = {k[:2] for k in res}
            if len(one) < len(res): print('      condition depends on the labelling, because hardCut does (B94, B107); these terms are 0 (evalD_gluonTarget)')
            continue
        for (nm, cut, r) in res: check((r == 'l_T') == (nm == 'T_{T}' and cut == 'real'), f'{name} {nm} {cut}: {r}')

# ---------- hard factors of the four graphs; exact in w = khat^+ - x P^+ (no cancellation at the soft end)
GRAPHS = ('ladder', 'outer left', 'outer right', 'struck')
def words(r, s):
    n, K, kc, S = V(n=1), V(w=1, r=1), V(w=1, r=1, l=-1), V(k=1, l=-1)
    return {'ladder': [kc, r, S, A, n, A, S, s], 'outer left': [kc, A, K, r, n, A, S, s],
            'outer right': [kc, r, S, A, n, s, K, A], 'struck': [kc, A, K, r, n, s, K, A]}
def numerators(w, lp, t, d, i):
    """w, lp, t = l_T^2 arrays; returns S^2, K^2 and the numerator of each graph"""
    lm = t / (2 * lp); kh = x * Pp + w
    dot = dotter({'n': (1.0, 0., 0.), 'k': (kh, 0., 0.), 'w': (w, 0., 0.), 'r': (0., qm, 0.), 'l': (lp, lm, np.sqrt(t)), 'P': (Pp, 0., 0.)})
    return -2 * kh * lm, 2 * w * qm, {g: -proj(lambda r, s: words(r, s)[g], d, dot, i) / 2 for g in GRAPHS}
def den(g, S2, K2, eta):                                                # i0 = eta, + left of the cut, - right
    S, K = S2 + 1j * eta, K2 + 1j * eta
    return {'ladder': S * S.conj(), 'outer left': S * K.conj(), 'outer right': S.conj() * K, 'struck': K * K.conj()}[g]

def de(n, T=3.75):                                                      # tanh-sinh on (0, 1): node, 1 - node, weight
    s = np.linspace(-T, T, n); q = PI * np.sinh(s); a, b = 1 / (1 + np.exp(-q)), 1 / (1 + np.exp(q))
    return a, b, (s[1] - s[0]) * PI * np.cosh(s) * a * b

# ---------- densities (xi, k^-, k_T^2)
XB = 0.6
def dens_jump(xi, km, kT2): return np.where((xi > 0) & (xi <= 1), 1.0, 0.0) * np.clip(-km, 0, 1) * np.exp(-(np.abs(km) + kT2) / m ** 2)
def dens_hoelder(xi, km, kT2):
    y = np.clip(xi, 0, 1); k2 = 2 * y * Pp * km - kT2
    return np.where(xi > 0, (0.3 + np.abs(y - XB) ** 0.5) * (1 - y) ** 0.5, 0.0) * np.clip(-km, 0, 1) * np.exp(-(np.abs(k2) + kT2) / m ** 2)
def target_nodes(n=14):
    gl = SB['gl']; (a, wa), (b, wb), (t, wt) = gl(0, 1, n), gl(1, 12, n), gl(0, 9 * m * m, n)
    km = -np.concatenate([a, b]); wk = np.concatenate([wa, wb])
    KM, KT = np.meshgrid(km, t, indexing='ij'); return KM.ravel(), KT.ravel(), (wk[:, None] * wt[None, :] * PI).ravel()
KM, KT, WO = target_nodes()
def f0(dens, xi): return (WO[:, None] * dens(xi[None, :], KM[:, None], KT[:, None])).sum(0) / (2 * PI) ** 4

# ---------- region term
def grid(n, breaks):
    """nodes (l^+, u) with t = 2 l^+ q^- u, pieces between the lines khat^+ = xi_b P^+; also 1 - u and w without cancellation"""
    a, b, wt = de(n); out = []; ends = [x] + list(breaks)
    for e0, e1 in zip(ends, ends[1:]):                                  # l^+ in ((e0 - x)P, (e1 - x)P)
        lp = Pp * ((e0 - x) + (e1 - e0) * a); wl = wt * (e1 - e0) * Pp
        gap = Pp * (e1 - e0) * b                                        # (e1 - x)P - l^+
        prev0 = np.zeros(n); prev1 = np.ones(n)                         # u and 1 - u at the lower end of the u piece
        for eb in [e for e in breaks if e >= e1]:
            v1 = lp / ((eb - x) * Pp); u1 = (gap if eb == e1 else (eb - x) * Pp - lp) / ((eb - x) * Pp)
            L = u1 - prev0
            u = prev0[:, None] + L[:, None] * a[None, :]; v = v1[:, None] + L[:, None] * b[None, :]
            out.append((np.repeat(lp[:, None], n, 1), u, v, wl[:, None] * L[:, None] * wt[None, :])); prev0, prev1 = u1, v1
    return [np.concatenate([o[k].ravel() for o in out]) for k in range(4)]

ETAS = (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 0.0)
def region(dens, breaks, epss, n):
    lp, u, v, wt = grid(n, breaks); keep = (wt > 0) & (u > 0) & (v > 0) & (lp > 0); lp, u, v, wt = (a[keep] for a in (lp, u, v, wt))
    t = 2 * lp * qm * u; w = lp / v; xi = np.minimum(x + w / Pp, 1.0); cols, keys = [], []
    for eps in epss:
        d = 4 - 2 * eps; pre = (2 * PI) ** (-8 + 2 * eps) * (4 * PI) ** 2 / (4 * PI)
        meas = pre * PI ** (1 - eps) / G(1 - eps) * t ** (-eps) * 2 * lp * qm * wt * (PI / lp) * (PI / (qm * v))
        for i in (1, 2):
            S2, K2, N = numerators(w, lp, t, d, i)
            for g in GRAPHS:
                for eta in ETAS: cols.append(meas * N[g] / den(g, S2, K2, eta)); keys.append((eps, i, g, eta))
    M = np.array(cols).T; val = np.zeros(len(keys), complex)
    for r in range(0, KM.size, 16):                                     # at each (k^-, k_T) the full inner integral, then the target sum
        s = slice(r, r + 16); D = dens(xi[None, :], KM[s, None], KT[s, None])
        val += WO[s] @ (D @ M.real + 1j * (D @ M.imag))
    return dict(zip(keys, val)), lp.size

def kernel(dens, breaks, eps, i, g, n=400):
    pr = real_profile(Fr(eps).limit_denominator(1000), i, 1 / Q, {'ladder': 'a', 'struck': 'c'}.get(g, 'b')); c, r, a0 = pr
    a, _, wt = de(n); ends = [x] + list(breaks); tot = 0.0
    for e0, e1 in zip(ends, ends[1:]):
        o = (e0 - x) + (e1 - e0) * a; xi = np.minimum(x + o, 1.0); z = x / xi    # dz/z = dxi/xi, 1 - z = o/xi
        K = c * (o / x) ** (-eps) / (z ** (a0 + (i == 2)) * (o / xi)) * sum(q * z ** k for k, q in enumerate(r))
        tot += (wt * (e1 - e0) / xi * K * f0(dens, xi)).sum()
    return W[i] * tot * (0.5 if g.startswith('outer') else 1)

def main():
    classify()
    print('1. (v, rho) Lebesgue integral / radial form at fixed l^+, integrand with a jump (ladder, F2, eta = 0.1)')
    for eps in (-0.3, -0.45):
        for frac in (0.2, 0.7):
            lp = frac * (1 - x) * Pp; t0 = 2 * lp * qm * (1 - frac); a, b, wt = de(161)
            def F(t):
                v = 1 - t / (2 * lp * qm); S2, K2, N = numerators(lp / v, lp, t, 4 - 2 * eps, 2); return (N['ladder'] / den('ladder', S2, K2, 0.1)).real / v
            rad = PI ** (1 - eps) / G(1 - eps) * (wt * t0 * (t0 * a) ** (-eps) * F(t0 * a)).sum()
            s2 = t0 * a[:, None]; top = np.sqrt(t0 * b)[:, None]; rh = top * a[None, :]                   # d^2v = pi d|v|^2
            two = 2 * PI ** (-eps) / G(-eps) * (PI * wt[:, None] * t0 * top * wt[None, :] * rh ** (-2 * eps - 1) * F(s2 + rh ** 2)).sum()
            print(f'   eps={eps} l^+/max={frac}: {two / rad:.10f}'); check(abs(two / rad - 1) < 1e-6, 'form (ii) = form (i)')
    print('2. hard factor at xi = 1 (eta = 0): min |H|, max |H|, sign changes over 2000 l^+')
    fr = (np.arange(2000) + .5) / 2000; lp = fr * (1 - x) * Pp; t = 2 * lp * qm * (1 - fr)
    for eps in (-0.3, -0.45, -0.01):
        for i in (1, 2):
            S2, K2, N = numerators(np.full_like(lp, (1 - x) * Pp), lp, t, 4 - 2 * eps, i); s = f'   eps={eps} F{i}: '
            for g in GRAPHS:
                H = (N[g] / den(g, S2, K2, 0.0)).real; ch = int((np.diff(np.sign(H)) != 0).sum())
                s += f'{g} {abs(H).min():.2e} {abs(H).max():.2e} {ch}; '; check(abs(H).max() > 1e-3 and ch <= 2 and (H != 0).all(), f'edge {g} F{i}')
            print(s)
    print('3. region term / kernel side - 1 at eta = ' + ', '.join(f'{e:g}' for e in ETAS))
    for name, dens, br in (('jump at xi = 1', dens_jump, (1.0,)), ('Hoelder, kink at 0.6', dens_hoelder, (XB, 1.0))):
        epss = (-0.3, -0.45); r1, n1 = region(dens, br, epss, 281); r0, _ = region(dens, br, epss, 201)
        print(f'   {name}: {n1} (l^+, l_T) nodes, {KM.size} target nodes')
        for eps in epss:
            for i in (1, 2):
                for g in GRAPHS:
                    k = kernel(dens, br, eps, i, g); e = [abs(r1[eps, i, g, h] / k - 1) for h in ETAS]
                    gr = max(abs(r1[eps, i, g, h] / r0[eps, i, g, h] - 1) for h in ETAS)
                    rate = math.log(e[3] / e[4]) / math.log(100)
                    print(f'      eps={eps} F{i} {g:11s} kernel {k:+.6e} | ' + ' '.join(f'{v:.1e}' for v in e) + f' | rate eta^{rate:.2f}, grid {gr:.0e}', flush=True)
                    check(e[5] < 1e-6, f'{name} {g} F{i} eps={eps}: eta = 0'); check(all(a > b for a, b in zip(e[1:4], e[2:5])) and e[4] < 0.02, f'{name} {g} F{i} eps={eps}: limit')
                    check(gr < 1e-3, f'{name} {g}: grid'); check(abs(k) > 1e-12, 'kernel side is 0')
    print('OK' if not FAIL else f'{len(FAIL)} checks FAILED'); sys.exit(bool(FAIL))
main()
