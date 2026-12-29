#!/usr/bin/env python3
"""Soft and jet regions of the one-loop DIS cuts (issue #378, NOTES/plan-soft-jet-regions.md).

numpy only, a few seconds.  Run: python3 -I scripts/soft_jet_regions_check.py
Own Dirac traces; this does not run the Lean evaluator.  Feynman gauge, photon indices with -g, blob gamma^- phi(k+).
Fixed coordinates: (k-, k_T, l-, l_T).  Cuts fix k+; virtual l+ by upper residues (no arc term).
  states: V = {K}, K^2 = 0;   R = {K-l, l}, K^2 = M^2 = (l_T - y K_T)^2/(y(1-y)), y = l-/K-.
Printed exponent e: value * measure ~ lam^e.  e = 0: leading (logarithm).  e > 0: suppressed.
  jet ray:  l_T = y K_T + lam u, y fixed   (measure lam^2)
  soft ray: l- = lam a, l_T = lam u        (measure lam^3)
Terms: G exact; TA, TJ, TS = gluon collinear to target, to the struck quark, soft (light-like approximators).
"""
import math
import numpy as np
LD = np.longdouble
GP = np.kron([[0, 2], [0, 0]], np.eye(2)).astype(np.clongdouble)      # (gamma^+)^2 = (gamma^-)^2 = 0, {g+, g-} = 2
GM = np.kron([[0, 0], [1, 0]], np.eye(2)).astype(np.clongdouble)
GT = [np.kron([[1, 0], [0, -1]], 1j * np.array(m)).astype(np.clongdouble) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]])]
PAIR = [(GP, GM, 1), (GM, GP, 1), (GT[0], GT[0], -1), (GT[1], GT[1], -1)]
def sl(v): return v[0] * GM + v[1] * GP - v[2] * GT[0] - v[3] * GT[1]
def sq(v): return 2 * v[0] * v[1] - v[2] ** 2 - v[3] ** 2
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def sand(M): return sum(e * x @ M @ y for x, y, e in PAIR)
def tr(M): return np.trace(M).real

XB = LD(0.3)
class Kin:
    def __init__(s, Q2=10, km=-0.4, kT=(0.3, 0.2), phi=None):
        s.Q2 = LD(Q2); s.qp, s.qm = -XB, s.Q2 / (2 * XB); s.km = LD(km); s.kT = (LD(kT[0]), LD(kT[1]))
        s.Km = s.km + s.qm; s.kV = -s.qp + (s.kT[0] ** 2 + s.kT[1] ** 2) / (2 * s.Km)     # k+ on the cut V
        s.phi = phi or (lambda kp: 1 / (1 + (kp / LD(0.5)) ** 2) ** 2)
    def k(s, kp): return (kp, s.km, *s.kT)
    def K(s, kp): return (kp + s.qp, s.Km, *s.kT)

def upper(num, D):
    """i int dl+/(2 pi) num(l+)/prod(a l+ + b + i0), upper residues only."""
    out = LD(0)
    for i, (a, b) in enumerate(D):
        if a < 0:
            z = -b / a; r = num(z) / a
            for j, (c, d) in enumerate(D):
                if j != i: r = r / (c * z + d)
            out -= r
    return out

def lin(p, lm, lT, sgn=1):
    """(p - l)^2 as a l+ + b, or l^2 for p = 0"""
    m = p[1] - lm
    return (-2 * m, 2 * p[0] * m - (p[2] - lT[0]) ** 2 - (p[3] - lT[1]) ** 2)

def vertex(s, term, lm, lT):
    """(V, R) of the vertex graph for one term."""
    lp = (lT[0] ** 2 + lT[1] ** 2) / (2 * lm); T0 = tr(sand(s.Km * GP) @ GM)
    kV = s.kV; k, K = s.k(kV), s.K(kV); L2 = (2 * lm, -lT[0] ** 2 - lT[1] ** 2)
    fps = 1 / (4 * lm * (s.Km - lm)); feik = 1 / (4 * lm * s.Km)
    if term == "G":
        def N(k, K, l): return -sum(e * tr(sand(sl(K) @ x @ sl(sub(K, l))) @ sl(sub(k, l)) @ y @ GM) for x, y, e in PAIR)
        V = s.phi(kV) * upper(lambda z: N(k, K, (z, lm, *lT)), [L2, lin(K, lm, lT), lin(k, lm, lT)])
        Kml = sub(K, (0, lm, *lT)); pp = lp + (Kml[2] ** 2 + Kml[3] ** 2) / (2 * Kml[1]); kR = pp - s.qp
        kr, Kr, l = s.k(kR), s.K(kR), (lp, lm, *lT)
        R = s.phi(kR) * fps * N(kr, Kr, l) / (sq(Kr) * sq(sub(kr, l)))
    elif term == "TJ":                       # Wilson line along w1 (plus) at the target end; phi at the V point
        def N(K, l): return tr(sand(sl(K) @ GM @ sl(sub(K, l))) @ GM) / lm
        V = s.phi(kV) * upper(lambda z: N(K, (z, lm, *lT)), [L2, lin(K, lm, lT)])
        Kml = sub(K, (0, lm, *lT)); Kr = s.K(lp + (Kml[2] ** 2 + Kml[3] ** 2) / (2 * Kml[1]) - s.qp)
        R = s.phi(kV) * fps * N(Kr, (lp, lm, *lT)) / sq(Kr)
    elif term == "TA":                       # K gluon at H, 1/l+; phi at k+ = kV + l+
        def N(k, l): return -2 * s.Km * tr(sand(s.Km * GP) @ sl(sub(k, l)) @ GP @ GM)
        V = s.phi(kV) * upper(lambda z: N(k, (z, lm, *lT)), [L2, (-2 * s.Km, LD(0)), lin(k, lm, lT)])
        kr = s.k(kV + lp); l = (lp, lm, *lT)
        R = s.phi(kV + lp) * feik * N(kr, l) / (2 * s.Km * lp * sq(sub(kr, l)))
    elif term == "TS":
        V = s.phi(kV) * upper(lambda z: 2 * s.Km * T0 / lm, [L2, (-2 * s.Km, LD(0))])
        R = s.phi(kV) * feik * (2 * s.Km * T0 / lm) / (2 * s.Km * lp)
    return V / (2 * s.Km), R

def struck(s, lm, lT):
    """Struck line: V = residue at the double pole K^2 = 0 (left and right halves), R at K^2 = M^2."""
    y = lm / s.Km; r = (lT[0] - y * s.kT[0], lT[1] - y * s.kT[1]); M2 = (r[0] ** 2 + r[1] ** 2) / (y * (1 - y))
    aT = (s.kT[0] - lT[0], s.kT[1] - lT[1]); am = s.Km - lm
    a = ((aT[0] ** 2 + aT[1] ** 2) / (2 * am), am, *aT)
    def f(K2):                               # phi * N at the given K^2, quark K-l on shell
        kp = s.kV + K2 / (2 * s.Km); KK = sl(s.K(kp))
        return s.phi(kp) * tr(sand(KK @ sand(sl(a)) @ KK) @ GM)
    c = 1 / (4 * lm * am); h = min(M2, LD(1)) * LD(1e-3)
    return c * (-(f(h) - f(-h)) / (2 * h) / M2 - f(LD(0)) / M2 ** 2), c * f(M2) / M2 ** 2

def real_only(s, which, lm, lT):
    """Rung, photon-gluon fusion (a: |t|^2, b: crossed).  One cut each; l = gluon or antiquark."""
    lp = (lT[0] ** 2 + lT[1] ** 2) / (2 * lm); l = (lp, lm, *lT); aT = (s.kT[0] - lT[0], s.kT[1] - lT[1]); am = s.Km - lm
    kp = lp + (aT[0] ** 2 + aT[1] ** 2) / (2 * am) - s.qp; k = s.k(kp); p = sub(s.K(kp), l); f = s.phi(kp) / (4 * lm * am)
    kl = sub(k, l); pk = sub(p, k)
    if which == "rung": return f * -tr(sl(kl) @ sand(GM) @ sl(kl) @ sand(sl(p))) / sq(kl) ** 2
    if which == "pgf-a": return f * sum(tr(sand(sl(p)) @ sl(kl) @ g @ sl(l) @ g @ sl(kl)) for g in GT) / sq(kl) ** 2
    return f * sum(e * tr(sl(p) @ x @ sl(kl) @ g @ sl(l) @ y @ sl(pk) @ g) for g in GT for x, y, e in PAIR) / (sq(kl) * sq(pk))

U = (LD(0.8), LD(-0.6))
def jet(s, y): return lambda lam: ((LD(y) * s.Km), (LD(y) * s.kT[0] + lam * U[0], LD(y) * s.kT[1] + lam * U[1]))
def soft(s, a=0.7): return lambda lam: (LD(a) * lam, (lam * U[0], lam * U[1]))
def slope(f, ray, meas, l1=1e-3, l2=1e-4):
    a, b = abs(f(*ray(LD(l1)))), abs(f(*ray(LD(l2))))
    return float(np.log(a / b) / math.log(l1 / l2)) + meas if a > 0 and b > 0 else math.inf

def show(name, fun, ray, meas):
    V, R = slope(lambda *p: fun(*p)[0], ray, meas), slope(lambda *p: fun(*p)[1], ray, meas)
    S = slope(lambda *p: sum(fun(*p)), ray, meas); C = slope(lambda *p: fun(*p)[0] + LD(1.1) * fun(*p)[1], ray, meas)
    print(f"  {name:34s} V {V:6.2f}   R {R:6.2f}   V+R {S:6.2f}   control V+1.1R {C:6.2f}")

def main():
    s = Kin(); on = Kin(km=0, kT=(0, 0)); G = lambda s: (lambda *p: vertex(s, "G", *p))
    print("1. exponents per cut and in the cut sum (0 = leading)")
    for y in (0.2, 0.7): show(f"vertex, jet, y = {y}", G(s), jet(s, y), 2)
    for y in (0.2, 0.7): show(f"struck line, jet, y = {y}", lambda *p: struck(s, *p), jet(s, y), 2)
    show("vertex, soft, k on shell", G(on), soft(on), 3)
    show("struck line, soft gluon", lambda *p: struck(on, *p), soft(on), 3)
    show("vertex, soft, k^2 < 0 fixed", G(s), soft(s), 3)
    print("   target-collinear ray l- ~ lam^2, l_T ~ lam, k on shell (measure lam^4): must NOT cancel")
    show("vertex, target-collinear", G(on), lambda lam: (LD(0.7) * lam ** 2, (lam * U[0], lam * U[1])), 4)
    print("2. graphs with one cut: exponent")
    for w in ("rung", "pgf-a", "pgf-b"):
        sq_ = lambda lam: (on.Km - LD(0.7) * lam, (lam * U[0], lam * U[1]))
        print(f"  {w:8s} jet pair {slope(lambda *p: real_only(s, w, *p), jet(s, 0.3), 2):5.2f}   l soft"
              f" {slope(lambda *p: real_only(on, w, *p), soft(on), 3):5.2f}   K-l soft {slope(lambda *p: real_only(on, w, *p), sq_, 3):5.2f}")
    print("3. weight in k+ (vertex, jet, y = 0.2): Hoelder kink |k+ - kV|^a at the V point, and a step just above it")
    for a in (0.25, 0.5):
        t = Kin(phi=lambda kp, a=a: 1 + abs(kp - Kin().kV) ** LD(a)); show(f"kink a = {a}: expect 2a = {2*a}", G(t), jet(t, 0.2), 2)
    t = Kin(phi=lambda kp: LD(1) if kp <= Kin().kV + LD(1e-30) else LD(0)); show("step (sees which cut)", G(t), jet(t, 0.2), 2)
    print("4. soft window at Q^2 = 1e10, k^2 fixed: value * lam^3 at l- = 0.7 lam q-/Q, l_T = lam (Breit-frame soft), normalised")
    b = Kin(Q2=1e10); rr = b.qm / LD(1e5); n0 = None
    for lam in (1e-8, 1e-6, 1e-5, 1e-3, 1e-1, 1e1, 1e3, 1e5 / 3):
        lam = LD(lam); V, R = vertex(b, "G", LD(0.7) * lam * rr, (lam * U[0], lam * U[1])); w = lam ** 3
        n0 = n0 or abs(vertex(b, "G", LD(0.7) * rr, U)[0])
        print(f"  lam {float(lam):8.1e}   V {float(V*w/n0):10.3e}   R {float(R*w/n0):10.3e}   V+R {float((V+R)*w/n0):10.3e}")
    print("5. approximators: cut sums of TJ and TS, and per-cut remainder G - TA - TJ + TS relative to G")
    rng = np.random.default_rng(1)
    for nm, kk in (("k of the target leg", s), ("k-hat of T_H (k- = k_T = 0)", on)):
        mx = {"TJ": 0, "TS": 0, "TA": 0}
        for _ in range(200):
            lm = LD(rng.uniform(0.02, 0.98)) * kk.Km; lT = (LD(rng.normal()), LD(rng.normal()))
            for w in mx:
                V, R = vertex(kk, w, lm, lT); mx[w] = max(mx[w], float(abs(V + R) / (abs(V) + abs(R))))
        print(f"  {nm:28s} max |V+R|/(|V|+|R|), 200 points: " + "  ".join(f"{w} {mx[w]:.1e}" for w in mx) + "   (TA is the control)")
    b = Kin(Q2=1e8); rr = b.qm / LD(1e4)
    rays = {"soft": lambda e: (LD(0.7) * rr, U), "jet": lambda e: (LD(0.3) * b.Km, (LD(0.3) * b.kT[0] + U[0], LD(0.3) * b.kT[1] + U[1])),
            "target-coll.": lambda e: (LD(0.7), U), "soft/target edge": lambda e: (LD(7), U), "soft/jet edge": lambda e: (LD(0.01) * b.Km, U)}
    for nme, ray in rays.items():
        p = ray(0); v = {w: vertex(b, w, *p) for w in ("G", "TA", "TJ", "TS")}
        rel = [float(abs(v["G"][i] - v["TA"][i] - v["TJ"][i] + v["TS"][i]) / abs(v["G"][i])) for i in (0, 1)]
        ov = [float(abs(v["G"][i] - v["TA"][i] - v["TJ"][i]) / abs(v["G"][i])) for i in (0, 1)]
        ah = [float(abs(v["G"][i] - v["TA"][i]) / abs(v["G"][i])) for i in (0, 1)]
        cut = float(abs(sum(v["G"]) - sum(v["TA"])) / max(abs(v["G"][0]), abs(v["G"][1])))
        print(f"  {nme:17s} V {rel[0]:.1e} R {rel[1]:.1e} | no overlap term (control) V {ov[0]:.1e} R {ov[1]:.1e} |"
              f" only TA, per cut V {ah[0]:.1e} R {ah[1]:.1e} | only TA, cut sum {cut:.1e}")
    print("6. sum over cuts of n ordered states = divided difference of phi (n = 2, 3, 4)")
    for n in (2, 3, 4):
        E = np.sort(rng.uniform(0, 1, n)); f = np.sin; w = [1 / np.prod([E[b] - E[a] for a in range(n) if a != b]) for b in range(n)]
        T = [f(E)]
        for j in range(1, n): T.append((T[-1][1:] - T[-1][:-1]) / (E[j:] - E[:-j]))
        d = sum(wi * f(e) for wi, e in zip(w, E)); w[0] *= 1.1
        print(f"  n = {n}: difference {abs(d - T[-1][0]):.1e}   control (one weight * 1.1) {abs(sum(wi*f(e) for wi, e in zip(w, E)) - T[-1][0]):.1e}")

if __name__ == "__main__":
    main()
