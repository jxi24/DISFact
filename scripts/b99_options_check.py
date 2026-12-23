#!/usr/bin/env python3
"""B99 study: evaluation variables for the region terms at one loop (NOTES/design-region-variables.md).

numpy (as b21_cuts_check.py).  Run: python3 -B scripts/b99_options_check.py   (about 30 s)
It re-implements the evaluator's rules with explicit Dirac traces; it does not run the Lean evaluator.
Orderings: vertex (virtual V, real interference R), struck line (S: V = left + right halves, R), rung (R only).
Terms: "G" exact, "0" = T_{T}, "C" = C_{T,x} (vertex) or C_{T,x,y} (rung), "0C" = nested.
Variables: "minus" = (k^-, k_T, l^-, l_T), virtual l^+ by residues (option A);
           "plus"  = (k^+, k_T, l^+, l_T), virtual l^- by residues, k-hat^+ by [GE.E14m] (current evaluator).
Residues: upper half plane, no arc term ([LF.27a] damping).  Blob gamma^- phi, photon indices with -g.
Dropped common factors: (2 pi)^-8, g^2 C_F, charges.  Feynman gauge.
"""
import math
from fractions import Fraction
import numpy as np
LD = np.longdouble                # 80-bit floats: the corner scan cancels many digits

# light-cone basis with (gamma^+)^2 = (gamma^-)^2 = 0 exactly (no rounding): gamma^+ = 2 s_+ x 1, gamma^- = s_- x 1
GP = np.kron([[0, 2], [0, 0]], np.eye(2)).astype(np.clongdouble); GM = np.kron([[0, 0], [1, 0]], np.eye(2)).astype(np.clongdouble)
GT = [np.kron([[1, 0], [0, -1]], 1j * np.array(m)).astype(np.clongdouble) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]])]
PAIR = [(GP, GM, 1), (GM, GP, 1), (GT[0], GT[0], -1), (GT[1], GT[1], -1)]          # sum over gamma^a .. gamma_a


def sl(v): return v[0] * GM + v[1] * GP - v[2] * GT[0] - v[3] * GT[1]
def sq(v): return 2 * v[0] * v[1] - v[2] ** 2 - v[3] ** 2
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sand(M): return sum(e * x @ M @ y for x, y, e in PAIR)
def proj(M): return GM / 2 * np.trace(GP @ M) / 2


XB = 0.3
class Kin:
    def __init__(s, Q2=10.0, km=-0.4, kT=(0.3, 0.2)):
        s.Q2 = Q2; s.q = (-XB, Q2 / (2 * XB), 0.0, 0.0); s.km = km; s.kT = kT; s.Km = km + s.q[1]
        s.kT2 = kT[0] ** 2 + kT[1] ** 2
def phi(kp, km, kT): return math.exp(-0.5 * abs(km)) / (1 + (kp / 0.5) ** 2) ** 2      # smooth in k^+


# numerators.  A-side and H-side momenta are separate, so that every region term is the same function.
def N_vertex(kA, KH, lH, l, kglu):
    """Tr[Phi g^nu K g_a (K-l) g_nu (k-l) g^a] (-1); K-gluon: l-slash at the H end, n at the A end, 1/l^+."""
    t = 0
    if not kglu:
        for x, y, e in PAIR:
            t += e * np.trace(sand(sl(KH) @ x @ sl(sub(KH, lH))) @ sl(sub(kA, l)) @ y @ GM)
        return -t
    A = proj(sl(sub(kA, l)) @ GP @ GM)
    return -np.trace(sand(sl(KH) @ sl(l) @ sl(sub(KH, lH))) @ A) / l[0]


def N_struck(l): return -np.trace(GM @ sand(-2 * sl(l)))
def N_rung(kA, l, KH, projd):
    A = sand(GM); A = sl(sub(kA, l)) @ A @ sl(sub(kA, l))
    if projd: A = proj(A)
    return -np.trace(A @ sand(sl(KH)))


def upper(num, D):
    """2 pi^2 x residue sum of num(z)/prod(a z + b + i0), D = [(a, b), ...]: 0 if all poles are on one side,
    otherwise closed on the side with fewer poles.  This differs from the damped value [LF.27a] (upper side)
    at most by the arc constant, which does not depend on l_T (check 2a) and is removed by F_0 of the uvSub ray."""
    up = [i for i, d in enumerate(D) if d[0] < 0]; lo = [i for i, d in enumerate(D) if d[0] > 0]
    if not up or not lo: return 0.0
    return res(num, D, up) if len(up) <= len(lo) else -res(num, D, lo)


def res(num, D, idx):
    t = 0
    for i in idx:
        a, b = D[i]; z = -b / a; r = num(z) / a
        for j, (c, d) in enumerate(D):
            if j != i: r /= c * z + d
        t += r
    return 2 * math.pi ** 2 * t


# ---------- option (A): fixed (k^-, k_T, l^-, l_T) ----------
def virt(o, term, K, lm, lT):
    lt2 = lT[0] ** 2 + lT[1] ** 2; q = K.q; kT = K.kT
    hat = term != "G"; nested = term in ("0", "0C")
    kp = -q[0] if hat else -q[0] + K.kT2 / (2 * K.Km)
    k = (kp, K.km, *kT); kh = (kp, 0.0, 0.0, 0.0)
    kA = kh if nested else k; KH = add(kh if hat else k, q); f = phi(kp, K.km, kT)
    L = lambda z: (z, lm, lT[0], lT[1])
    Dl = (2 * lm, -lt2)
    dT = lambda p: (p[2] - lT[0]) ** 2 + (p[3] - lT[1]) ** 2
    Dq = lambda p: (-2 * (p[1] - lm), 2 * p[0] * (p[1] - lm) - dT(p))
    if o == "struck":
        return (upper(lambda z: N_struck(L(z)), [Dl, Dq(KH)]) * f / KH[1]).real
    if term in ("C", "0C"):
        # hard line (P-hat - l-hat)^2 = -2 l^+ q^-;  the 1/l^+ of the K-gluon cancels l-hat-slash = l^+ gamma^-
        num = lambda z: N_vertex(kA, KH, (z, 0, 0, 0), L(z), True)
        n1, n2 = num(1.0), num(2.0)               # linear in z = l^+; z = 0 is a pole position
        lin = lambda z: n1 + (n2 - n1) * (z - 1)
        return (upper(lin, [Dl, Dq(kA), (-2 * q[1], 0.0)]) * f / KH[1]).real
    return (upper(lambda z: N_vertex(kA, KH, L(z), L(z), False), [Dl, Dq(kA), Dq(KH)]) * f / KH[1]).real


def real(o, term, K, lm, lT):
    q = K.q; kT = K.kT; hat = term != "G"; Pm = q[1] if hat else K.Km
    if lm <= 0: return 0.0
    if term not in ("C", "0C") and lm >= Pm: return 0.0
    lt2 = lT[0] ** 2 + lT[1] ** 2; l = (lt2 / (2 * lm), lm, *lT)
    if term in ("C", "0C"): kp = -q[0] + l[0]
    else:
        d2 = lt2 if hat else (kT[0] - lT[0]) ** 2 + (kT[1] - lT[1]) ** 2
        kp = -q[0] + l[0] + d2 / (2 * (Pm - lm))
    k = (kp, K.km, *kT); kh = (kp, 0.0, 0.0, 0.0); f = phi(kp, K.km, kT)
    KHp = l[0] + (0 if term in ("C", "0C") else d2 / (2 * (Pm - lm)))              # K^+ without the rounding of k^+ + q^+
    kA = kh if term in ("0", "0C") else k; KH = (KHp, q[1], 0.0, 0.0) if hat else (KHp, K.Km, *kT)
    w = -math.pi ** 2 / (lm * ((Pm - lm) if term in ("G", "0") else q[1])) * f
    kl = sq(sub(kA, l))
    if o == "struck": return (w * N_struck(l) / sq(KH)).real
    if o == "rung":
        KHl = sub(KH, l if term in ("G", "0") else (l[0], 0, 0, 0))
        return (w * N_rung(kA, l, KHl, term in ("C", "0C")) / kl ** 2).real
    if term in ("C", "0C"):
        return (w * N_vertex(kA, KH, (l[0], 0, 0, 0), l, True) / (kl * sq(KH))).real
    return (w * N_vertex(kA, KH, l, l, False) / (kl * sq(KH))).real


# ---------- current evaluator: fixed (k^+, k_T, l^+, l_T), l^- by residues, [GE.E14m] ----------
def plus_real(o, term, K, kp, lp, lT):
    """Same point as `real`, times |d(k^-, l^-)/d(k^+, l^+)| (hardMap's slope; for G the exact cut Jacobian)."""
    Kp = kp + K.q[0]
    if not 0 < lp < Kp: return 0.0
    lt2 = lT[0] ** 2 + lT[1] ** 2; s2 = (K.kT[0] - lT[0]) ** 2 + (K.kT[1] - lT[1]) ** 2; lm = lt2 / (2 * lp)
    K1 = Kin(K.Q2, lm + s2 / (2 * (Kp - lp)) - K.q[1], K.kT)
    return real(o, term, K1, lm, lT) * lt2 / (2 * lp ** 2) * s2 / (2 * (Kp - lp) ** 2)


def plus_virt(o, term, K, kp, lp, lT):
    Kp = kp + K.q[0]; q = K.q; kT = K.kT; hat = term != "G"; nested = term in ("0", "0C")
    km = K.kT2 / (2 * Kp) - q[1]; k0 = -q[0] if hat else kp
    k = (k0, km, *kT); kh = (k0, 0.0, 0.0, 0.0); kA = kh if nested else k; KH = add(kh if hat else k, q)
    w = phi(k0, km, kT) * (K.kT2 / (2 * Kp ** 2) / q[1] if hat else 1 / Kp)
    lt2 = lT[0] ** 2 + lT[1] ** 2; L = lambda z: (lp, z, lT[0], lT[1]); Dl = (2 * lp, -lt2)
    dT = lambda p: (p[2] - lT[0]) ** 2 + (p[3] - lT[1]) ** 2
    Dq = lambda p: (-2 * (p[0] - lp), 2 * p[1] * (p[0] - lp) - dT(p))
    if o == "struck": return (upper(lambda z: N_struck(L(z)), [Dl, Dq(KH)]) * w).real
    if term in ("C", "0C"):
        return (upper(lambda z: N_vertex(kA, KH, (lp, 0, 0, 0), L(z), True), [Dl, Dq(kA)]) * w / (-2 * lp * q[1])).real
    return (upper(lambda z: N_vertex(kA, KH, L(z), L(z), False), [Dl, Dq(kA), Dq(KH)]) * w).real


def plus_total(o, terms, K, kp, lp, lT):
    r = sum(SGN[t] * plus_real(o, t, K, kp, lp, lT) for t in terms); v = 0.0
    if o != "rung":
        for t in terms:
            F = lambda u: plus_virt(o, t, K, kp, lp, u)
            F0, F1, A = ray(F, lT, 1 + K.Q2); r2 = lT[0] ** 2 + lT[1] ** 2
            v += SGN[t] * (F(lT) - F0 - F1 / math.sqrt(r2) - A / (r2 + 4.0))
    return r + v


REG = {"vertex": ("0", "C", "0C"), "struck": ("0",), "rung": ("0", "C", "0C")}
SGN = {"G": 1, "0": -1, "C": -1, "0C": 1}


def fit_weights(n=7):
    """Rows w_m with c_m = sum_j w_m[j] F(2^j L) for F(r) = sum_{m<n} c_m (L/r)^m (exact inverse, Fractions)."""
    M = [[Fraction(1, 2 ** (j * m)) for m in range(n)] + [Fraction(int(i == j)) for i in range(n)] for j in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for r in range(n):
            if r != i: M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
    return [[LD(x.numerator) / LD(x.denominator) for x in row[n:]] for row in M]
FIT = fit_weights()


def ray(F, lT, D):
    """(F_0, F_-1, A) of uvSubtractionRay along lT-hat: fit in 1/|l_T| beyond the mass scale D and |l_T|."""
    r = np.hypot(*lT); w = (lT[0] / r, lT[1] / r); L = 30 * np.sqrt(LD(D + r * r))
    f = [F((L * 2 ** j * w[0], L * 2 ** j * w[1])) for j in range(len(FIT))]
    return tuple(sum(x * y for x, y in zip(FIT[m], f)) * L ** m for m in range(3))


def virt_sub(o, t, K, lm, lT, mu2=4.0):
    if o == "rung": return 0.0
    F = virt(o, t, K, lm, lT)
    if t in ("C", "0C") and lm > 0: return F         # O(|l_T|^-4) at fixed l^- > 0: F_0 = F_-1 = A = 0
    if F == 0.0: return 0.0                          # l^- outside the support
    F0, F1, A = ray(lambda v: virt(o, t, K, lm, v), lT, 1 + K.Q2 * (1 + abs(lm) / K.q[1])); r2 = lT[0] ** 2 + lT[1] ** 2
    return F - F0 - F1 / math.sqrt(r2) - A / (r2 + mu2)


def total(o, terms, K, lm, lT, parts=False):
    r = sum(SGN[t] * real(o, t, K, lm, lT) for t in terms)
    v = sum(SGN[t] * virt_sub(o, t, K, lm, lT) for t in terms) if o != "rung" else 0.0
    return (r, v) if parts else r + v


E = (0.6, 0.8)
def v2(r): return (LD(r) * LD(E[0]), LD(r) * LD(E[1]))


if __name__ == "__main__":
    K = Kin()
    print("0. exact graph, y = l^-/P^- = 0.35, l_T = y k_T + delta e: delta^2 x (real, virtual), sum")
    for o in ("struck", "vertex"):
        for d in (1e-1, 1e-2, 1e-3):
            lT = (0.35 * K.kT[0] + .6 * d, 0.35 * K.kT[1] + .8 * d)
            r, v = total(o, ("G",), K, 0.35 * K.Km, lT, True)
            print(f"   {o} {d:.0e}: {d*d*r: .5e} {d*d*v: .5e}   delta*sum {d*(r+v): .2e}")
    print("1. T_{T} alone, l^- = y q^-, l_T = delta e: delta^2 x (real, virtual), sum x delta^2")
    for o in ("struck", "vertex", "rung"):
        for y in (0.2, 0.7):
            for d in (1e-1, 1e-3):
                r, v = total(o, ("0",), K, y * K.q[1], v2(d), True)
                print(f"   {o} y={y} {d:.0e}: {d*d*r: .5e} {d*d*v: .5e}  sum {d*d*(r+v): .2e}")

    # ---- corner scan: |l^-| = c lam^a, |l_T| = lam^b; w = lam^(a+2b) |sum|; local slope of log w in log lam
    dirs = [(a / 2, b / 2) for a in range(-4, 5) for b in range(-2, 3) if (a, b) != (0, 0)]
    def slopes(F, a, b, c, p0=0.0, sh=(0.0, 0.0)):
        """Two local slopes of log(lam^(a+2b) |F|); a point is flagged if both are < 0.2."""
        lam = [LD(x) for x in (1e-2, 1e-3, 1e-4)]; x = []
        for l in lam:
            t = v2(l ** LD(b)); x.append(abs(F(p0 + LD(c) * l ** LD(a), (t[0] + sh[0], t[1] + sh[1]))) * l ** LD(a + 2 * b))
        if x[2] < 1e-8: return None
        s1, s2 = (float(np.log(max(x[j], LD(1e-300)) / x[j + 1]) / np.log(LD(10))) for j in (0, 1))
        return (round(s1, 2), round(s2, 2)) if s1 < 0.2 and s2 < 0.2 else None
    def scan(F, ds, cs, **kw):
        out = [((a, b, c),) + (z,) for a, b in ds for c in cs for z in [slopes(F, a, b, c, **kw)] if z]
        return out or "ok"
    print("2. corner scan |l^-| = 0.7 lam^a, |l_T| = lam^b (plus: |l^+|); weight lam^(a+2b) |sum| must fall; flagged: slopes < 0.2")
    for o in ("struck", "vertex", "rung"):
        for ts in dict.fromkeys([("G",), ("0",), REG[o], ("G",) + REG[o]]):
            F = lambda m, t: total(o, ts, K, m, t)
            print(f"   minus {o:6s} {'+'.join(ts):9s}: {scan(F, dirs, (0.7, -0.7))}")
        ds = [d for d in dirs if d[0] >= 1 and d[1] >= 0]       # l^+ -> 0; k^+ = 0.31, so 0 < l^+ < 0.01 for the real cut
        for ts in (REG[o], ("G",) + REG[o]):
            print(f"   plus  {o:6s} {'+'.join(ts):9s}: {scan(lambda m, t: plus_total(o, ts, K, 0.31, m, t), ds, (0.7,))}")
    print("   minus, endpoints l^- -> k^-, P^-, q^- from both sides, l_T -> 0 or fixed, and l_T -> l^- k_T/P^-:")
    for o in ("struck", "vertex", "rung"):
        bad = []
        for p0 in (K.km, K.Km, K.q[1]):
            for sh in ((0.0, 0.0), (p0 / K.Km * K.kT[0], p0 / K.Km * K.kT[1])):
                z = scan(lambda m, t: total(o, ("G",) + REG[o], K, m, t), [(a, b) for a in (.5, 1, 2) for b in (0, .5, 1, 2)], (0.7, -0.7), p0=LD(p0), sh=sh)
                if z != "ok": bad += z
        print(f"      {o}: {bad or 'ok'}")

    def born(hat, K):
        kp = -K.q[0] + (0 if hat else K.kT2 / (2 * K.Km)); k = (kp, 0.0, 0.0, 0.0) if hat else (kp, K.km, *K.kT)
        P = add(k, K.q); return float((math.pi / P[1] * phi(kp, K.km, K.kT) * -np.trace(GM @ sand(sl(P)))).real)
    NORM = math.pi / (2 * math.pi) ** 4 * 16 * math.pi ** 2      # d^2l_T = pi dl_T^2, (2 pi)^-4, 1/a at g^2 C_F = 1
    def tail(F, lo, hi, n=40, ang=8):
        t = 0
        for i in range(n):
            for j in range(ang):
                th = 2 * math.pi * (j + .5) / ang
                t += ray(lambda v: F(lo + (hi - lo) * (i + .5) / n, v), (math.cos(th), math.sin(th)), 1 + 3 * K.Q2)[2] / ang / n * (hi - lo)
        return float(t) * NORM
    print("3. coefficient of dl_T^2/l_T^2 of the virtual cuts / Born, units a (= pole a/eps; delta_2 = -a/eps):")
    m = {(o, t): tail(lambda x, v: virt(o, t, K, x, v), lo, hi) / born(t != "G", K) for o, t, lo, hi in
         (("struck", "G", 0, K.Km), ("struck", "0", 0, K.q[1]), ("vertex", "0", 0, K.q[1]), ("vertex", "C", K.km, 0))}
    m["vertex", "G"] = (tail(lambda x, v: virt("vertex", "G", K, x, v), K.km, 0) + tail(lambda x, v: virt("vertex", "G", K, x, v), 0, K.Km)) / born(False, K)
    m["vertex", "0C"] = 0.0
    kp = 0.31; Kp = kp - XB; K1 = Kin(K.Q2, K.kT2 / (2 * Kp) - K.q[1], K.kT); J = K.kT2 / (2 * Kp ** 2); P = {}
    for o, t, brk in (("struck", "G", (0, Kp)), ("struck", "0", (0, XB)), ("vertex", "G", (0, Kp, kp)), ("vertex", "0", (0, XB)), ("vertex", "C-0C", (0, XB))):
        F = (lambda x, v: plus_virt(o, "C", K, kp, x, v) - plus_virt(o, "0C", K, kp, x, v)) if t == "C-0C" else (lambda x, v: plus_virt(o, t, K, kp, x, v))
        P[o, t] = sum(tail(F, a, b) for a, b in zip(brk, brk[1:])) / (born(t != "G", K1) * (K1.Km / Kp if t == "G" else J))
    print("   minus:", {f"{a} {b}": round(x, 6) for (a, b), x in m.items()}); print("   plus: ", {f"{a} {b}": round(x, 6) for (a, b), x in P.items()})
    print("   needed for [R.15a.3]: region part of Gamma - sum_R = -(covariant pole of Gamma) x T_0 Born: struck +1, vertex -1")
    print(f"   minus: struck {-m['struck','0']:+.4f}, vertex {-m['vertex','0']-m['vertex','C']+m['vertex','0C']:+.4f};  plus: struck {-P['struck','0']:+.4f}, vertex {-P['vertex','0']-P['vertex','C-0C']:+.4f}")
    assert abs(m['struck','0'] + 1) < 1e-4 and abs(m['vertex','0'] + m['vertex','C'] - 1) < 1e-3 and abs(P['vertex','0'] + 1) < 1e-3

    print("4. option (C): after the l^+ integral at fixed l_T, constant blob: coefficient of dl_T^2/l_T^2 as l_T -> 0, units a x T_0 Born")
    def after(o, ts, lt, plus, n=6000):
        t = 0; globals()["phi"] = lambda *a: 1.0
        for i in range(n):                                        # y = l_T^2/(2 l^+ q^-) = l^-/q^-, log grid
            y = 10 ** (-5 + 10 * (i + .5) / n); lm = y * K.q[1]; lp = lt * lt / (2 * lm); v = (lt * .6, lt * .8)
            f = (sum(SGN[u] * (plus_real(o, u, K, kp, lp, v) + plus_virt(o, u, K, kp, lp, v)) for u in ts) * lp / J if plus else
                 sum(SGN[u] * (real(o, u, K, lm, v) + virt(o, u, K, lm, v)) for u in ts) * lm)
            t += f * math.log(10) * 10 / n * lt * lt
        b = born(True, K); globals()["phi"] = PHI; return float(t) * NORM / b
    PHI = phi
    for o, ts in (("struck", ("0",)), ("vertex", ("0", "0C"))):
        print(f"   {o} {'+'.join(ts)}: plus {after(o, ts, 1e-4, True):+.4f}   minus {after(o, ts, 1e-4, False):+.4f}")

    print("5. pointwise accuracy (H5 `hard`, `collinear`): |sum_R remainder| / sum |terms|, k_T fixed, k^- ~ 1/Q^2; real and virtual separately")
    for Q2 in (1e1, 1e3, 1e5):
        Kq = Kin(Q2, -0.1 * 0.6 / Q2, K.kT); row = []
        for name, lm, r in (("hard", .3 * Kq.q[1], .4 * math.sqrt(Q2)), ("collinear", .7 / Q2, 0.5)):
            for o in ("struck", "vertex", "rung"):
                for fn, tag in ((real, "R"), (virt, "V")):
                    if o == "rung" and tag == "V" or o == "struck" and name == "collinear": continue
                    x = [SGN[t] * fn(o, t, Kq, LD(lm), v2(r)) for t in ("G",) + REG[o]]
                    row.append(f"{name[:4]} {o[0]}{tag} {float(abs(sum(x)) / sum(map(abs, x))):.0e}")
        print(f"   Q^2 = {Q2:.0e}: " + ", ".join(row))
    print("   (A') with the common map l^- = (l^+/K^+) q^- : exact l^-/q^- of the real cut against the mapped one at a hard point:")
    for lp, Kp_, r in ((.1, .4, 1.5), (.2, .4, 1.5)):
        print(f"      l^+ {lp}, K^+ {Kp_}, l_T {r}: exact y {r*r/(2*lp)/K.q[1]:.3f}, mapped y {lp/Kp_:.3f}")

    print("6. C_{T,x} virtual at k_T = 0 against u, v closed forms (note, section 3), and the dim-reg value in both orders")
    K0 = Kin(10.0, -0.4, (0.0, 0.0)); M = 2 * XB * 0.4; ref = None
    for lm, t in ((.3, .5), (2., 3.), (-.1, .5), (-.3, 2.)):
        x = float(virt("vertex", "C", K0, LD(lm), v2(math.sqrt(t * M)))); u = lm / .4; w = -u
        g = 1 / (t * (1 + u + t)) if lm > 0 else -t / ((1 - w + t) * (w * (1 - w) + t)); ref = ref or x / g
        print(f"      l^- {lm:+.1f} t {t}: ratio {x / g / ref:.10f}"); assert abs(x / g / ref - 1) < 1e-9
    G = math.gamma
    for e in (-.3, .2):
        B = lambda a, b: G(a) * G(b) / G(a + b); c = math.pi / math.sin(math.pi * e)
        n1 = G(-e) * G(1 + e) / e; n2 = c * (-1 / e - B(2 - e, -e)); old = c * B(-e, 2 - e)
        print(f"      eps {e}: l^- order {n1 - n2:.10f}   l^+ order {old:.10f}"); assert abs(n1 - n2 - old) < 1e-9 * abs(old)
