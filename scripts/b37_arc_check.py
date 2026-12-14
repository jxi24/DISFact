#!/usr/bin/env python3
"""B37 (a) check: symmetric-cutoff l^- integral of a virtual light-front loop, deg P = n - 1.

Integrand (GE.E29 / LF.20 notation): f(t) = P(t) / prod_j (2 x_j (t + r_j) - E_j + i eta),
E_j = |l_T + r_jT|^2 + m_j^2.

A. lim_{L->oo} int_{-L}^{L} f = (prod 2x_j)^{-1} (2 pi i sum_{x_j<0} Res_j - pi i p_lead)
   (residues of P/prod(t - z_j) as in LF.12a; p_lead = leading coefficient of P).
B. In the region where all x_j > 0 the value is the pure arc term -pi i p_lead / prod(2 x_j):
   independent of l_T and eta. Its transverse integral int d^2 l_T is quadratically divergent in
   d = 4 (zero only as a scaleless dim-reg integral). The covariant (-,-) tensor component
   int d^d l (l^-)^2 / (D1 D2 D3) = sum p_i^- p_j^- C_ij is UV finite and has no such term.
C. 2D toy (no transverse directions): int d^2 l l^- / (D1 D2) is finite covariantly,
   = i pi p^- int_0^1 x dx / (m^2 - x(1-x) p^2), but the symmetric l^- value S(l^+) behaves like
   -i pi / (4 p^+ |l^+ - p^+|) on both sides of l^+ = p^+: not integrable in l^+.
"""
import mpmath as mp

mp.mp.dps = 30
I = mp.mpc(0, 1)


def sym_cutoff(P, x, r, E, eta, L):
    f = lambda t: mp.polyval(P, t) / mp.fprod([2 * xj * (t + rj) - Ej + eta * I
                                               for xj, rj, Ej in zip(x, r, E)])
    poles = sorted(set([-rj + Ej / (2 * xj) for xj, rj, Ej in zip(x, r, E)]))
    pts = [-L] + [p for p in poles if -L < p < L] + [L]
    # extra breakpoints for the long tails
    pts = sorted(set(pts + [s * 10 ** k for k in range(0, 12) for s in (-1, 1) if 10 ** k < L]))
    return mp.quad(f, pts)


def sym_limit(P, x, r, E, eta, L=mp.mpf(10) ** 8):
    a, b = sym_cutoff(P, x, r, E, eta, L), sym_cutoff(P, x, r, E, eta, 2 * L)
    return 2 * b - a  # Richardson: remainder is c/L + O(1/L^2)


def residue_formula(P, x, r, E, eta):
    n = len(x)
    z = [-rj + (Ej - eta * I) / (2 * xj) for xj, rj, Ej in zip(x, r, E)]
    pref = 1 / mp.fprod([2 * xj for xj in x])
    res = sum(mp.polyval(P, z[j]) / mp.fprod([z[j] - z[k] for k in range(n) if k != j])
              for j in range(n) if x[j] < 0)
    arc = -mp.pi * I * P[0]  # P in mpmath polyval order: P[0] is the leading coefficient
    return pref * (2 * mp.pi * I * res + arc), pref * 2 * mp.pi * I * res


print("A. symmetric-cutoff limit vs residues + arc (n = 3, deg P = 2)")
P = [mp.mpf('1.3'), mp.mpf('-0.4'), mp.mpf('0.7')]
for x in ([0.6, -0.5, -1.1], [0.6, 1.5, -1.1], [-0.6, -0.5, -1.1], [0.6, 0.5, 1.1]):
    x = [mp.mpf(v) for v in x]
    r, E, eta = [mp.mpf('0.3'), mp.mpf('-0.2'), mp.mpf('0.9')], [mp.mpf('1.0'), mp.mpf('2.0'), mp.mpf('0.5')], mp.mpf('0.4')
    num = sym_limit(P, x, r, E, eta)
    full, res_only = residue_formula(P, x, r, E, eta)
    print(f"  x={[float(v) for v in x]}: numeric {mp.nstr(num, 10)} | res+arc {mp.nstr(full, 10)} | res only {mp.nstr(res_only, 10)}")

print("B. all x_j > 0: value vs l_T (E_j = lT^2 + m_j^2); arc term = -pi i p/prod(2x)")
x = [mp.mpf('0.6'), mp.mpf('0.5'), mp.mpf('1.1')]
r, m2 = [mp.mpf('0.3'), mp.mpf('-0.2'), mp.mpf('0.9')], [mp.mpf('1.0'), mp.mpf('0.0'), mp.mpf('0.5')]
for lT2 in (mp.mpf('0.1'), mp.mpf('10'), mp.mpf('1000')):
    E = [lT2 + v for v in m2]
    print(f"  lT^2={mp.nstr(lT2, 4)}: {mp.nstr(sym_limit([1, 0, 0], x, r, E, mp.mpf('0.4')), 10)}"
          f"  (arc {mp.nstr(-mp.pi * I / mp.fprod([2 * v for v in x]), 10)})")

print("C. 2D toy  int d^2l l^- / ((l^2 - m^2)((l-p)^2 - m^2))")
m2, pp, pm = mp.mpf(1), mp.mpf(1), mp.mpf('0.3')  # p^+ = 1, p^- = 0.3, p^2 = 0.6 < 4 m^2
cov = I * mp.pi * pm * mp.quad(lambda u: u / (m2 - u * (1 - u) * 2 * pp * pm), [0, 1])
print(f"  covariant value: {mp.nstr(cov, 10)}")
for d in (mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('0.001')):
    for side in (-1, 1):
        lp = pp + side * d
        x = [lp, lp - pp]
        S, _ = residue_formula([1, 0], x, [0, -pm], [m2, m2], mp.mpf('1e-6'))
        print(f"  l+ - p+ = {mp.nstr(side * d, 3)}: S * |l+ - p+| = {mp.nstr(S * d, 8)}")
