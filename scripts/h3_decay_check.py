#!/usr/bin/env python3
"""Numerical checks for NOTES/h3-decay-study.md (H3 clause `decay`, issue #366).  Run: python3 -I scripts/h3_decay_check.py

Units M = P+ = 1.  Two-leg cut amplitude at (k, k), xi = k+/P+, spectator mass squared s = (P - k)^2.
  k^2 = xi - (xi s + kT^2)/(1 - xi),   k- = [1 - (s + kT^2)/(1 - xi)]/2,   S = 1 + |k^2| + kT^2.
Both legs carry k, so `decay` at power N asks  xi^(2(1-eta)) |A| <= C S^(-2N).
Target: A = xi^(-1/2) (1-xi)^4 h(s) exp(-kT^2), h a smooth bump on 1.5 < s < 4 (eta = 3/4).
Controls are marked CONTROL: the script fails if one of them passes.
"""
import numpy as np

ok = True
def report(name, good, text):
    global ok
    ok &= bool(good)
    print(f"[{'ok' if good else 'FAIL'}] {name}: {text}")

S1, S2, ETA = 1.5, 4.0, 0.75
def bump(s):
    u = (2 * s - S1 - S2) / (S2 - S1)
    r = np.zeros_like(u); i = np.abs(u) < 1
    r[i] = np.exp(1 - 1 / (1 - u[i] ** 2))
    return r
def k2_of(e, s, t): return (1 - e) - ((1 - e) * s + t) / e          # e = 1 - xi, t = kT^2
def km_of(e, s, t): return (1 - (s + t) / e) / 2
def size(e, s, t): return 1 + np.abs(k2_of(e, s, t)) + t
def amp(e, s, t, a=4): return (1 - e) ** -0.5 * e ** a * bump(s) * np.exp(-t)
def slope(x, y): return np.polyfit(np.log(x), np.log(y), 1)[0]

s, t = np.meshgrid(np.linspace(S1, S2, 401), np.linspace(0, 40, 801), indexing="ij")
def sup(e, N, a=4):
    return np.max((1 - e) ** (2 * (1 - ETA)) * amp(e, s, t, a) * size(e, s, t) ** (2 * N))

# 1 kinematics of the mass gap, s >= M^2
rng = np.random.default_rng(1)
xi = rng.uniform(1e-4, 1 - 1e-4, 10**6); sr = 1 + rng.exponential(1, 10**6) * rng.integers(0, 2, 10**6)
tr = rng.exponential(1, 10**6) * rng.integers(0, 2, 10**6)
k2, km = k2_of(1 - xi, sr, tr), km_of(1 - xi, sr, tr)
report("identity", np.allclose(k2, 2 * xi * km - tr, rtol=1e-9, atol=1e-9), "k^2 = 2 k+ k- - kT^2")
r1, r2 = np.max(k2 / (xi**2 / (1 - xi))), np.max(km / (xi / (2 * (1 - xi))))
report("gap", r1 <= -1 + 1e-9 and r2 <= -1 + 1e-9, f"max of k^2(1-xi)/xi^2 = {r1:.6f}, of 2k-(1-xi)/xi = {r2:.6f} (both <= -1)")
bad = rng.uniform(0, 1, 10**6)
report("CONTROL gap, s < M^2", np.max(k2_of(1 - xi, bad, tr) / (xi**2 / (1 - xi))) > -1, "bound violated, as it must be")

# 2 tree density: direct integral over k- and kT^2 (grid in k-, not in s)
def f0(e, a=4):
    tt = np.linspace(0, 40, 2001)
    lo, hi = km_of(e, S2, 40.0), km_of(e, S1, 0.0)
    tot = np.empty_like(tt)
    for i, x in enumerate(tt):
        m = np.linspace(km_of(e, S2, x), km_of(e, S1, x), 401)
        sp = e * (1 - 2 * m) - x
        tot[i] = np.trapezoid(amp(e, sp, x, a), m)
    return np.pi * np.trapezoid(tot, tt)
es = np.logspace(-4, -1.5, 8)
b = slope(es, [f0(e) for e in es])
report("f0", abs(b - 3) < 0.03, f"f0 ~ (1-xi)^{b:.3f}")

# 3 clause decay
es = np.logspace(-6, -2, 9)
for N, want in ((1.75, True), (2.0, True), (3.0, False), (6.0, False)):
    p = slope(es, [sup(e, N) for e in es]); good = p > -1e-2
    report(("uniform bound" if want else "CONTROL present clause") + f", N = {N}", good == want,
           f"sup ~ (1-xi)^{p:.2f}: {'bounded' if good else 'unbounded'}")
p = slope(es, [sup(e, 1.5, a=2) for e in es])
report("CONTROL f0 ~ (1-xi)^1, N = 3/2", p < -0.5, f"sup ~ (1-xi)^{p:.2f}: unbounded")
for N in (3, 6, 10):
    c = [max(sup(e, N) for e in np.linspace(d, 1 - 1e-6, 400)) for d in (0.2, 0.1, 0.05)]
    report(f"margin bound, N = {N}", np.all(np.isfinite(c)), "C(delta = .2, .1, .05) = " + ", ".join(f"{x:.3g}" for x in c))

# 4 alternative weight 1 + (1-xi)|k^2| + kT^2 with prefactor (1-xi)^beta
for beta, want in ((2, True), (4, True), (5, False)):
    v = [np.max(amp(e, s, t) * (1 + e * np.abs(k2_of(e, s, t)) + t) ** 12) / e**beta for e in es]
    p = slope(es, v)
    report(("" if want else "CONTROL ") + f"scaled weight, N = 6, beta = {beta}", (p > -1e-2) == want, f"sup ~ (1-xi)^{p:.2f}")

# 5 interior Hoelder clause: Lipschitz quotient with weight N = 6, margin 0.05
n = 4 * 10**5
def A_lc(x, m, v):
    e = 1 - x; return amp(e, e * (1 - 2 * m) - v**2, v**2)
def W(x, m, v): return (1 + np.abs(2 * x * m - v**2) + v**2) ** -12.0
q = []
for h in (1e-2, 1e-3, 1e-4, 1e-5):
    x = rng.uniform(0.06, 0.94, n); v = rng.uniform(0, 3, n)
    m = km_of(1 - x, rng.uniform(S1 - .1, S2 + .1, n), v**2)
    d = h * rng.uniform(-1, 1, (3, n)); d[0] = np.clip(d[0], -.01, .01)
    y = (x + d[0], m + d[1], v + d[2])
    q.append(np.max(np.abs(A_lc(x, m, v) - A_lc(*y)) / (2 * np.abs(d).sum(0) * (W(x, m, v) + W(*y)))))
report("Hoelder, alpha = 1, N = 6", max(q[1:]) < 3 * min(q[1:]), "quotient at steps 1e-2..1e-5: " + ", ".join(f"{z:.3g}" for z in q))

# 6 moments used by the proofs, for an amplitude that saturates S^(-2N0): int dm d^2k L^(r - 2 N0), L = 1+|m|+k^2
# = 2 pi int (L-1) L^(r-2N0) dL, so the power of the cutoff is 2 + r - 2 N0
def growth(N0, r):
    c = []
    for top in (1e4, 1e6, 1e8):
        u = np.linspace(0, np.log(top), 200001); L = np.exp(u)
        c.append(np.trapezoid((L - 1) * L ** (r - 2 * N0) * L, u))
    return (c[2] - c[1]) / (c[1] - c[0])      # -> 100^(2 + r - 2 N0): below 1 iff the integral converges
for name, N0, r, want in (("density, N0 = 1.6", 1.6, 0, True), ("one gluon, r = 1 (|eps| -> 1), N0 = 1.6", 1.6, 1, True),
                          ("ladder, r = 1.05 (|eps| = .05), N0 = 1.6", 1.6, 1.05, True),
                          ("CONTROL ladder, r = 1.05, N0 = 1.5", 1.5, 1.05, False), ("CONTROL ladder, r = 2, N0 = 2", 2, 2, False),
                          ("CONTROL density, N0 = 1", 1, 0, False)):
    g = growth(N0, r)
    report(name, (g < 0.9 if want else g > 0.99), f"increment 1e6..1e8 / increment 1e4..1e6 = {g:.3f} (converges iff < 1)")

# 7 leg pair k, k + y of the tree cat's ears, y- = Y -> infinity: int |k+|^(eta-1)|k+ + y+|^(eta-1) S(k)^-N S(k+y)^-N, eta = 1/2
def pair(Y, N, yp=-0.3):
    g = np.sinh(np.linspace(-18, 18, 1201)); tt = np.concatenate([[0], np.logspace(-3, 6, 120)]); tot = 0.0
    r = np.logspace(-9, np.log10(0.15), 90)
    for c, sg, top in ((0.0, 1, .15), (0.0, -1, .15), (-yp, 1, .15), (-yp, -1, .15)):
        vals = []
        for x in c + sg * r:
            w = abs(x) ** -.5 * abs(x + yp) ** -.5
            a = tt[:, None]
            m = np.sort(np.concatenate([a / (2 * x) + g / abs(x), a / (2 * (x + yp)) - Y + g / abs(x + yp)], axis=1), axis=1)
            F = ((1 + np.abs(2 * x * m - a) + a) * (1 + np.abs(2 * (x + yp) * (m + Y) - a) + a)) ** -N
            vals.append(w * np.pi * np.trapezoid(np.trapezoid(F, m, axis=1), tt))
        tot += np.trapezoid(np.array(vals) * r, np.log(r))
    return tot
Ys = np.array([1e2, 1e4, 1e6])
for N in (1.6, 4.0):
    v = [pair(Y, N) for Y in Ys]; p = slope(Ys, v)
    report(f"cat's ears leg pair, N = {N}", p < -0.2, "values " + ", ".join(f"{z:.3g}" for z in v) + f", power {p:.2f}")

# 8 1/k- in the two-leg amplitude: int dk- d^2kT rho/|k-| at xi -> 0; spectrum smooth down to s = M^2, or a line at s = M^2
xs = np.logspace(-8, -2, 7); u = np.linspace(-60, 12, 20001); T = np.exp(u)
def smooth(x):
    ss = np.logspace(-12, np.log10(3), 400)
    v = [np.trapezoid(np.exp(-T) / np.abs(km_of(1 - x, 1 + z, T)) * T, u) for z in ss]
    return np.trapezoid(np.array(v) * ss, np.log(ss))
a = [smooth(x) for x in xs]; l = [np.trapezoid(np.exp(-T) / np.abs(km_of(1 - x, 1.0, T)) * T, u) for x in xs]
report("1/k-, continuum from s = M^2", max(a) / min(a) < 1.2, f"{a[0]:.3f} (xi = 1e-8) .. {a[-1]:.3f} (1e-2): bounded")
report("1/k-, line at s = M^2", l[0] / l[-1] > 2, f"{l[0]:.2f} .. {l[-1]:.2f}: grows by {(l[0]-l[-1])/np.log(1e6):.2f} log(1/xi)")

print("ALL OK" if ok else "FAILURES")
raise SystemExit(not ok)
