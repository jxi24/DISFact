#!/usr/bin/env python3
"""[P5.V] at k = 2: absolute integrals of the summed 4-d remainder for the witness amplitude, struck, vertex, ladder.
Run: OMP_NUM_THREADS=1 python3 -I scripts/study_c_k2_remainder.py [struck|vertex|rung|check|control]   (numpy)
Vectorized copy of the option-(A) rules of scripts/b99_options_check.py (mode "minus": coordinates k^-, k_T, l^-, l_T; virtual l^+ by
residues; ray subtraction of G, T_T Gamma and C_x on their virtual cuts), with the witness amplitude
psi(k^-)^2 exp(-2|k^-| - 2 k_T^2) theta(0 < k^+ <= 1), P^+ = m = 1.  "check" compares with that script point by point.
Not included: the compensator term pi C b (bounded, integrable), colour, charges, (2 pi)^-8.  It does not run the Lean evaluator.
Photon tensor: "g" = -g part, "P" = the P^mu P^nu part, weight 4 x^2/Q^2 (gamma^- at both photon vertices).
Importance-sampled Monte Carlo: l^- log-distributed round 0, k^-, K^-, q^-; l_T round 0, k_T, y K_T; mixture density, so a
non-integrable corner shows as growth with the depth of the log range, and as a bad error."""
import importlib.util, math, os, sys
import numpy as np
LD = np.longdouble; XB = 0.3; MU2 = 4.0; RAYL = 30
GP = np.kron([[0, 2], [0, 0]], np.eye(2)).astype(complex); GM = np.kron([[0, 0], [1, 0]], np.eye(2)).astype(complex)
GT = [np.kron([[1, 0], [0, -1]], 1j * np.array(m)).astype(complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]])]
PAIR = [(GP, GM, 1), (GM, GP, 1), (GT[0], GT[0], -1), (GT[1], GT[1], -1)]
BAS = [GM, GP, -GT[0], -GT[1]]                                   # slash(v) = v+ GM + v- GP - v.GT
def sand(M): return sum(e * x @ M @ y for x, y, e in PAIR)
def proj(M): return GM / 2 * np.trace(GP @ M) / 2
def tens(photon):
    PH = PAIR if photon == "g" else [(GM, GM, 1)]
    ph = lambda M: sum(e * x @ M @ y for x, y, e in PH)
    V = np.zeros((4, 4, 4)); VK = np.zeros((4,) * 4); R = np.zeros((4, 4, 4)); RP = R.copy(); S = np.zeros(4)
    for a, A in enumerate(BAS):
        S[a] = (-np.trace(GM @ ph(-2 * A))).real
        for b, B in enumerate(BAS):
            for c, C in enumerate(BAS):
                V[a, b, c] = (-sum(e * np.trace(ph(A @ x @ B) @ C @ y @ GM) for x, y, e in PAIR)).real
                M = A @ sand(GM) @ B
                R[a, b, c] = (-np.trace(M @ ph(C))).real; RP[a, b, c] = (-np.trace(proj(M) @ ph(C))).real
                for d, D in enumerate(BAS):
                    VK[a, b, c, d] = (-np.trace(ph(A @ D @ B) @ proj(C @ GP @ GM))).real
    return V, VK, R, RP, S
TEN = {p: tens(p) for p in "gP"}
st = lambda *c: np.stack(np.broadcast_arrays(*c))
sq = lambda v: 2 * v[0] * v[1] - v[2] ** 2 - v[3] ** 2
def tri(T, a, b, c):
    r = 0
    for i, j, k in zip(*np.nonzero(T)): r = r + T[i, j, k] * a[i] * b[j] * c[k]
    return r
def quad(T, a, b, c, d):
    r = 0
    for i, j, k, l in zip(*np.nonzero(T)): r = r + T[i, j, k, l] * a[i] * b[j] * c[k] * d[l]
    return r
def nvert(p, kA, KH, lH, l, K):
    V, VK = TEN[p][:2]
    return quad(VK, KH, KH - lH, kA - l, l) / l[0] if K else tri(V, KH, KH - lH, kA - l)
def nrung(p, kA, l, KH, pr): return tri(TEN[p][3 if pr else 2], kA - l, kA - l, KH)
def nstruck(p, l): return sum(TEN[p][4][i] * l[i] for i in range(4))
def amp(kp, km, kx, ky):
    return np.where((kp > 0) & (kp <= 1) & (km < 0), np.minimum(1, np.maximum(0, -km)) ** 2 * np.exp(-2 * np.abs(km) - 2 * (kx ** 2 + ky ** 2)), 0)
AMP = amp
def real(o, t, p, q, km, kx, ky, lm, lx, ly):
    z = np.zeros_like(lm); hat = t != "G"; CC = t in ("C", "0C"); Pm = q + z if hat else km + q
    ok = (lm > 0) & (CC | (lm < Pm)) & (Pm > 0); lm = np.where(ok, lm, 1.0); Pd = np.where(ok & (not CC), Pm - lm, q)
    l = st(( lx ** 2 + ly ** 2) / (2 * lm), lm, lx, ly)
    d2 = z if CC else (lx ** 2 + ly ** 2 if hat else (kx - lx) ** 2 + (ky - ly) ** 2)
    KHp = l[0] + d2 / (2 * Pd); kp = XB + KHp; f = AMP(kp, km, kx, ky)
    kA = st(kp, z, z, z) if t in ("0", "0C") else st(kp, km, kx, ky)
    KH = st(KHp, q + z, z, z) if hat else st(KHp, km + q, kx, ky)
    w = np.where(ok, -math.pi ** 2 / (lm * Pd) * f, 0); kl = sq(kA - l)
    if o == "struck": return w * nstruck(p, l) / sq(KH)
    lh = st(l[0], z, z, z) if CC else l
    if o == "rung": return w * nrung(p, kA, l, KH - lh, CC) / kl ** 2
    return w * nvert(p, kA, KH, lh, l, CC) / (kl * sq(KH))
def virt(o, t, p, q, km, kx, ky, lm, lx, ly):
    z = np.zeros_like(lm); hat = t != "G"; nest = t in ("0", "0C"); CC = t in ("C", "0C"); Km = km + q
    ok = Km > 0; Kd = np.where(ok, Km, 1.0); Kp = z if hat else (kx ** 2 + ky ** 2) / (2 * Kd); kp = XB + Kp; f = np.where(ok | hat, AMP(kp, km, kx, ky), 0)
    ex = st(kp, km, kx, ky); hatk = st(kp, z, z, z); kA = hatk if nest else ex
    KH = st(Kp, q + z, z, z) if hat else st(Kp, Km, kx, ky)       # K^+ kept apart from XB: rounding
    dT = lambda P: (P[2] - lx) ** 2 + (P[3] - ly) ** 2
    D = [(2 * lm, -(lx ** 2 + ly ** 2))]; Dq = lambda P: (-2 * (P[1] - lm), 2 * P[0] * (P[1] - lm) - dT(P))
    if o == "struck": D += [Dq(KH)]
    else: D += [Dq(kA), (-2 * q + z, z) if CC else Dq(KH)]
    def num(s):
        L = st(s, lm, lx, ly)
        if o == "struck": return nstruck(p, L)
        return nvert(p, kA, KH, st(s, z, z, z), L, True) if CC else nvert(p, kA, KH, L, L, False)
    if CC:                                                       # numerator linear in l^+ (1/l^+ cancels)
        n1, n2 = num(z + 1), num(z + 2); num = lambda s: n1 + (n2 - n1) * (s - 1)
    nup = sum((a < 0).astype(int) for a, _ in D); nlo = len(D) - nup; useup = nup <= nlo; tot = 0
    for i, (a, b) in enumerate(D):
        sel = np.where(useup, a < 0, a > 0) & (nup > 0) & (nlo > 0); ad = np.where(sel, a, 1); s = np.where(sel, -b / ad, 0); r = num(s) / ad
        for j, (c, d) in enumerate(D):
            if j != i: v = c * s + d; r = r / np.where(sel, v, 1)
        tot = tot + np.where(sel, np.where(useup, r, -r), 0)
    return 2 * math.pi ** 2 * tot * f / np.where(hat, q, Kd)
def fitw(n):
    M = np.array([[LD(2) ** (-j * m) for m in range(n)] for j in range(n)]); I = np.eye(n, dtype=LD); A = np.concatenate([M, I], 1)
    for i in range(n):
        A[i] /= A[i, i].copy()
        for r in range(n):
            if r != i: A[r] = A[r] - A[r, i] * A[i]
    return A[:, n:]
FIT = fitw(7)
def virt_sub(o, t, p, q, km, kx, ky, lm, lx, ly):
    F = virt(o, t, p, q, km, kx, ky, lm, lx, ly)
    r = np.hypot(lx, ly); cx, cy = lx / r, ly / r; L = RAYL * np.sqrt(1 + (2 * q * XB) * (1 + np.abs(lm) / q) + r * r + kx ** 2 + ky ** 2)
    f = [virt(o, t, p, q, km, kx, ky, lm, L * 2 ** j * cx, L * 2 ** j * cy) for j in range(7)]
    F0, F1, A = (sum(FIT[m][j] * f[j] for j in range(7)) * L ** m for m in range(3))
    s = F - F0 - F1 / r - A / (r * r + MU2)
    return np.where((t in ("C", "0C")) & (lm > 0), F, s)
REG = {"struck": ("G", "0"), "vertex": ("G", "0", "C", "0C"), "rung": ("G", "0", "C", "0C")}; SGN = {"G": 1, "0": -1, "C": -1, "0C": 1}
def sums(o, q, x, vir=True, sub=True):
    Q2 = 2 * q * XB; T = {}
    for t in REG[o]:
        v = 0
        for p, w in (("g", 1.0), ("P", 4 * XB ** 2 / Q2)):
            v = v + w * real(o, t, p, q, *x)
            if o != "rung" and vir: v = v + w * (virt_sub if sub else virt)(o, t, p, q, *x)
        T[t] = SGN[t] * v
    return T
def logr(u, a, b): return 10 ** (a + (b - a) * u)
def sample(n, q, rng, depth):
    """returns points and density; depth = decades below the scales"""
    Q = math.sqrt(q); km = -rng.gamma(3, .5, n); s = .5; kx, ky = rng.normal(0, s, (2, n)); dk = 4 * km ** 2 * np.exp(2 * km) * np.exp(-(kx ** 2 + ky ** 2) / (2 * s * s)) / (2 * math.pi * s * s)
    cen = np.stack([0 * km, km, km + q, 0 * km + q]); W = [.55, .2, .15, .1]; lo, hi = -depth, math.log10(q) + depth / 2
    c = rng.choice(4, n, p=W); d = logr(rng.random(n), lo, hi) * rng.choice([-1, 1], n); lm = cen[c, np.arange(n)] + d
    dl = 0
    for i in range(4): a = np.abs(lm - cen[i]); dl = dl + W[i] * ((a > 10 ** lo) & (a < 10 ** hi)) / (2 * a * math.log(10) * (hi - lo))
    y = lm / (km + q); ct = np.stack([[0 * y, 0 * y], [kx, ky], [y * kx, y * ky]]); W = [.5, .2, .3]; lo, hi = -depth, math.log10(Q) + depth / 2
    c = rng.choice(3, n, p=W); r = logr(rng.random(n), lo, hi); th = rng.random(n) * 2 * math.pi; ii = np.arange(n)
    lx = ct[c, 0, ii] + r * np.cos(th); ly = ct[c, 1, ii] + r * np.sin(th); dt = 0
    for i in range(3): a = np.hypot(lx - ct[i, 0], ly - ct[i, 1]); dt = dt + W[i] * ((a > 10 ** lo) & (a < 10 ** hi)) / (2 * math.pi * a * a * math.log(10) * (hi - lo))
    return [np.asarray(v, LD) for v in (km, kx, ky, lm, lx, ly)], np.asarray(dk * dl * dt, float)
def run(o, Q2, n, depth, seed=1, a=.5, b=.5, vir=True, drop=()):
    q = Q2 / (2 * XB); rng = np.random.default_rng(seed); acc = []
    for _ in range(max(1, n // 20000)):
        x, den = sample(20000, q, rng, depth); T = sums(o, q, x, vir)
        for d in drop: T[d] = 0 * T["G"]
        km, kx, ky, lm, lx, ly = x; Q = math.sqrt(Q2)
        lam = Q + 0 * lm if o == "struck" else np.sqrt(np.maximum(np.abs(lm) + lx ** 2 + ly ** 2, np.abs(km - lm) + (kx - lx) ** 2 + (ky - ly) ** 2))
        coll = T["G"] + T.get("C", 0); mx = T["0"] + T.get("0C", 0); rem = coll + mx
        w1 = np.minimum(1, (1 / lam) ** b * (Q / lam) ** a); w2 = np.minimum(1, (lam / Q) ** a * lam ** b)
        acc.append([np.asarray(np.abs(v) / den, float) for v in (T["G"], rem, coll * w1, mx * w1, rem * w2)] + [np.asarray(rem / den, float)])
    A = np.concatenate(acc, 1); m = A.shape[1]
    return A.mean(1), A.std(1) / math.sqrt(m), np.abs(A[1]).max() / A[1].sum()
def report(o, Q2s, depths, n, **k):
    for depth in depths:
        for Q2 in Q2s:
            m, e, mx = run(o, Q2, n, depth, **k)
            print(f"  {o:6s} depth {depth} Q2 {Q2:7.0e}: " + "  ".join(f"{x:.3e}({y/abs(x)*100:.0f}%)" for x, y in zip(m, e)) + f"  max share {mx:.2f}", flush=True)
def check():
    d = os.path.dirname(os.path.abspath(__file__)); s = importlib.util.spec_from_file_location("O", os.path.join(d, "b99_options_check.py")); O = importlib.util.module_from_spec(s); s.loader.exec_module(O)
    global AMP
    AMP = lambda kp, km, kx, ky: np.exp(-.5 * np.abs(km)) / (1 + (kp / .5) ** 2) ** 2
    rng = np.random.default_rng(5); worst = 0; cnt = 0
    for o in REG:
        for t in REG[o]:
            for _ in range(25):
                Q2 = 10 ** rng.uniform(1, 3); km = -rng.uniform(.1, 1); kT = rng.normal(0, .5, 2); K = O.Kin(Q2, km, tuple(kT)); q = float(K.q[1])
                lm = rng.choice([rng.uniform(km, 0), rng.uniform(0, 1) * q]); lT = rng.normal(0, 1.5, 2)
                x = [np.array([v], LD) for v in (km, *kT, lm, *lT)]
                a = real(o, t, "g", q, *x)[0]; b = O.real(o, t, K, LD(lm), (LD(lT[0]), LD(lT[1])))
                prs = [(a, b)]
                if o != "rung": prs.append((virt_sub(o, t, "g", q, *x)[0], O.virt_sub(o, t, K, LD(lm), (LD(lT[0]), LD(lT[1])))))
                for a, b in prs:
                    if abs(b) > 1e-12: worst = max(worst, abs(float(a / b) - 1)); cnt += 1
                    elif abs(a) > 1e-9: print("  MISMATCH zero", o, t, a, b)
    AMP = amp; print(f"check against b99_options_check.py: {cnt} nonzero values, worst relative difference {worst:.1e}")
if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "check"
    print("columns: int|Gamma|, int|rem|, int|coll| w1, int|max| w1, int|rem| w2 (a = b = 1/2), int rem; relative MC error")
    if what == "check": check()
    elif what == "control":
        print(" virtual cuts dropped (must grow with depth):"); 
        for o in ("struck", "vertex"): report(o, (1e2,), (2, 4, 6), 40000, vir=False)
        print(" nested term dropped, ladder (must grow with depth):"); report("rung", (1e2,), (2, 4, 6), 100000, drop=("0C",))
    else:                                                        # mean over 4 seeds, error from their spread; then the depth
        for Q2 in (1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e9):
            R = np.array([run(what, Q2, 40000, 4, seed=k)[0][:5] for k in range(2, 6)])
            print(f"  {what:6s} Q2 {Q2:.0e}: " + "  ".join(f"{m:.3e}({e/m*50:.0f}%)" for m, e in zip(R.mean(0), R.std(0, ddof=1))), flush=True)
        print(" depth of the log range:"); report(what, (1e2,), (2, 4, 6), 100000)
