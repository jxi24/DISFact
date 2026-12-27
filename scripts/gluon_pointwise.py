"""Pointwise test of H5 `ApproximatorBounds` for the k = 2 photon-gluon graphs at d = 4 (NOTES/study-gluon-pointwise.md).

PASS CRITERION, written before the first run (m = P^+ = 1, x = .2; fixed gluon (k^-, k_T), l^-, l_T not integrated):
 H4 leaves the envelope E free, so H5 and H4 are jointly satisfiable at given a, b iff the minimal envelope
     E_min = max(|coll|, |max|) (Q/lam)^a + |rem| (lam/m)^b,   coll = G - T_c,  max = T_T - nested,  rem = coll - max
 has a power-suppressed weighted integral.  lam = fwdCollinearScale: ladder max over the lines p2, r1 of
 sqrt(|p^-| P^+ + p_T^2); box: Q (its only region {T} is maximal).
 C1 collinear: for l_T ~ m .. sqrt(Qm), sup of max(|coll|,|max|)/((lam/Q)^a E0) grows by < 2 from Q = 1e2 to 1e5
 C2 hard:      for all lam up to Q,     sup of |rem|/((m/lam)^b E0)             grows by < 2 from Q = 1e2 to 1e5
     with a = b = 1/2, E0 = 1/(l^-(l^- + m^2)) (power counting of the ladder).  Box: lam = Q in C2, C1 empty.
 C3 ends:      per-log density l^- int d^2l_T |rem| falls at l^- -> 0 (exponent > .25) and l^- -> infinity (< -.25)
 C4 weighted:  W(Q) = int dl^- d^2l_T min((lam/Q)^a,(m/lam)^b) E_min falls with exponent < -.25 between Q = 1e2 and 1e5
 PASS = C1, C2, C3, C4 for F1 and F2 and every k sampled.  C4 (with C3) is the decisive one; C1, C2 use one chosen envelope.

CHANGES after the first run (criterion C1-C4 not changed): the first run gave C4 = F in every row, control included.  Cause: q^- - l^-
was formed in floating point near l^- = q^- (1e10 - 1e10) in the integrator of W; p1^- is now carried separately.  Sample size of W halved, l^- grid 60 -> 45 points (run time).

Kinematics as in the Lean code: exact cut p1, p2 on shell; {T}: k -> (khat^+,0,0) in the hard part, blob at (khat^+,k^-,k_T);
{T,x,y}: r1 -> (r1^+,0,0) in the hard part; nested: k -> khat in the vertices x, y and lines r1, single quark projection.
Region terms use leading-power q, P.  l = p2 on the ladder.  Box: the k-flow depends on the chord, two cases c = 0, 1.
"""
import sys; sys.dont_write_bytecode = True
import numpy as np
X, M2 = .2, 1.
s0 = np.eye(2); sg = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)]
Z = np.zeros((2, 2)); g0 = np.block([[Z, s0], [s0, Z]]).astype(complex); gi = [np.block([[Z, s], [-s, Z]]) for s in sg]
Gp, Gm, G1, G2 = (g0 + gi[2]) / 2**.5, (g0 - gi[2]) / 2**.5, gi[0], gi[1]
BAS = np.array([Gm, Gp, -G1, -G2])                              # slash(v) = sum v_c BAS_c, v = (+, -, 1, 2)
def sl(v): return np.einsum('nc,cij->nij', v, BAS)
def sq(v): return 2 * v[:, 0] * v[:, 1] - v[:, 2]**2 - v[:, 3]**2
def vec(p, m, t): return np.stack([np.broadcast_to(p, m.shape), m, t[:, 0], t[:, 1]], 1)
def split(P, q, Q2):
    Pq = P[0] * q[1] + P[1] * q[0]; Pt2 = 2 * P[0] * P[1] + Pq**2 / Q2
    return [(.5, .5 / Pt2), (Pq / 2 / Pt2, 1.5 * Pq / Pt2**2)]
def photon(L, R, P, q, Q2):
    """sum over photon indices of tr[L g^al R g^be] W_{al be} for F1, F2"""
    tr = lambda A, B: np.einsum('nij,jk,nkl,li->n', L, A, R, B, optimize=True)
    g = -(tr(Gp, Gm) + tr(Gm, Gp) - tr(G1, G1) - tr(G2, G2)); Ps = P[0] * Gm + P[1] * Gp; pp = tr(Ps, Ps)
    return np.array([a * g + b * pp for a, b in split(P, q, Q2)])
def prof(kp): return np.where((kp > 0) & (kp < 1), kp * np.clip(1 - kp, 0, 1)**3, 0.)   # k^+ dependence of the target

class Setup:
    def __init__(s, Q, km, kT):
        s.Q2 = Q * Q; s.km = km; s.kT = np.array(kT); xN = 2 * X / (1 + (1 + 4 * X * X * M2 / s.Q2)**.5)
        s.P = (1., M2 / 2); s.q = (-xN, s.Q2 / 2 / xN); s.P0 = (1., 0.); s.q0 = (-X, s.Q2 / 2 / X)
        s.dq = X / (1 + (1 + 4 * X * X * M2 / s.Q2)**.5)          # q^- - q0^-, without cancellation
def on(pm, pT): return np.where(pm > 0, (pT**2).sum(1) / 2 / np.where(pm > 0, pm, 1), 0.)
def bubble_g(M):                                               # sum M^{ab} e_a X e_b, a, b in (-,1,2)
    B = BAS[1:]; return np.einsum('ab,aij,bkl->iljk', M, B, B, optimize=True)
def bubble_q(_=None):                                          # -g^mu X g_mu, X = Phi
    return -(np.einsum('ij,kl->iljk', Gp, Gm) + np.einsum('ij,kl->iljk', Gm, Gp) - np.einsum('ij,kl->iljk', G1, G1) - np.einsum('ij,kl->iljk', G2, G2))
def blob(kind, tgt, p2):                                       # what stands between the two r1 lines
    if kind == 'g': return np.einsum('iljk,njk->nil', bubble_g(tgt), sl(p2), optimize=True)
    return np.einsum('iljk,jk->il', bubble_q(), np.einsum('c,cij->ij', tgt, BAS))[None] + np.zeros((len(p2), 1, 1))

def fixedk(kind, S, lm, lT, tg, tgT, tgN, sgn=1., pm=None):
    """ladder: exact, T_T, T_c, nested at the points (l^-, l_T); tg, tgT, tgN = target tensor in exact/T_c, {T}, nested; pm = q0^- - l^-,
    passed separately because the difference loses all digits near l^- = q^-"""
    pm = S.q0[1] - lm if pm is None else pm; Q2 = S.Q2; lp = on(lm, lT); p2 = vec(lp, lm, lT); out = []
    # exact
    p1m = pm + S.dq + S.km; p1T = S.kT - lT; p1 = vec(on(p1m, p1T), p1m, p1T); r = vec(p1[:, 0] - S.q[0], S.km - lm, S.kT - lT)
    ok = (lm > 0) & (p1m > 0); kp = r[:, 0] + lp
    w = np.where(ok, prof(kp), 0) / np.where(ok, p1m * lm, 1); R = sl(r)
    out.append(photon(sl(p1), R @ blob(kind, tg, p2) @ R, S.P, S.q, Q2) * w / sq(r)**2)
    # {T}
    p1m = pm; p1 = vec(on(p1m, -lT), p1m, -lT); r = vec(p1[:, 0] + X, -lm, -lT); ok = (lm > 0) & (p1m > 0); kp = r[:, 0] + lp
    w = np.where(ok, prof(kp), 0) / np.where(ok, p1m * lm, 1); R = sl(r); r2 = np.where(ok, sq(r), 1)
    out.append(sgn * photon(sl(p1), R @ blob(kind, tgT, p2) @ R, S.P0, S.q0, Q2) * w / r2**2)
    # {T,x,y} and nested
    for t, km, kT in ((tg, S.km, S.kT), (tgN, 0., 0 * S.kT)):
        r = vec(X, km - lm, kT - lT); R = sl(r); b = np.einsum('ij,nji->n', Gp, R @ blob(kind, t, p2) @ R) / 4
        p1 = vec(0., 0 * lm + S.q0[1], 0 * lT); w = prof(X + lp) / (S.q0[1] * lm)
        out.append(photon(sl(p1), b[:, None, None] * Gm, S.P0, S.q0, Q2) * w / sq(r)**2)
    return out
def box(S, p2m, p2T, tg, tgT, c, sgn=1., pm=None):
    """12*: exact, T_T at the point given by the exact p2; {T} sees p2 - c k"""
    out = []; pm = S.q0[1] - p2m if pm is None else pm
    for ex, t in ((1, tg), (0, tgT)):
        q, P = (S.q, S.P) if ex else (S.q0, S.P0); km, kT = (S.km, S.kT) if ex else (0., 0 * S.kT)
        a, aT = (p2m, p2T) if ex else (p2m - c * S.km, p2T - c * S.kT); b, bT = (pm + S.dq + S.km, kT - aT) if ex else (pm + c * S.km, -aT); ok = (a > 0) & (b > 0)
        p2 = vec(on(a, aT), np.where(ok, a, 1), aT); p1 = vec(on(b, bT), np.where(ok, b, 1), bT)
        r1 = vec(p1[:, 0] - q[0], a * 0 + km - a, kT - aT); r2 = vec(q[0] - p2[:, 0], b - km, -aT); kp = p1[:, 0] - q[0] + p2[:, 0]
        w = np.where(ok, prof(kp), 0) / np.where(ok, a * b, 1); d = np.where(ok, sq(r1) * sq(r2), 1)
        # tr[p1 g^al r1 G_a p2 g^be r2 G_b] M^{ab}: move G_b p1 to the front, sum over (a, b)
        res = 0
        for i in range(3):
            for j in range(3):
                if t[i, j]: res = res + t[i, j] * phot2(BAS[1 + j] @ sl(p1), sl(r1) @ BAS[1 + i] @ sl(p2), sl(r2), P, q, S.Q2)
        out.append((1 if ex else sgn) * res * w / d)
    return out
def phot2(L, R, E, P, q, Q2):                                  # tr[L g^al R g^be E]
    return photon(E @ L, R, P, q, Q2)

def targets(kT):
    k = np.array(kT); iso = np.zeros((3, 3), complex); iso[1, 1] = iso[2, 2] = 1
    lin = np.zeros((3, 3), complex); lin[1:, 1:] = np.outer(k, k) - .5 * k @ k * np.eye(2)
    v = np.array([[0, .9, .3 + .4j], [0, -.2j, .6]]); gen = sum(np.outer(a, a.conj()) for a in v)
    v2 = np.array([[.7, .9, .3 + .4j], [-.4 + .3j, -.2j, .6]]); mi = sum(np.outer(a, a.conj()) for a in v2)
    return {'a iso': iso, 'b lin': lin, 'c gen': gen, 'd M^-': mi}
def TT(M): M = M.copy(); M[0] = 0; M[:, 0] = 0; return M
def AV(M): return np.diag([0, 1, 1]) * (M[1, 1] + M[2, 2]) / 2
def variant(v, M):                                             # (tensor in {T}, tensor in nested, sign of {T})
    return {'V0': (AV(M), M, -1.), 'V0K': (AV(M), 0 * M, -1.), 'V1': (AV(M), AV(M), 1.), 'V2': (TT(M), TT(M), 1.)}[v]
# quark control: Phi = phi^+ g^- + phi^- g^+ - phi_T.g_T, tensor = (phi^+, phi^-, phi_T); lead = code (nested keeps full Phi), proj = Phi projected
QT = {'q lead': lambda S: np.array([1., 0, 0, 0]), 'q phiT': lambda S: np.array([1., 0, .5, -.3]), 'q phi-': lambda S: np.array([1., .4, 0, 0])}
def PQ(t): return t * np.array([1., 0, 0, 0])

KS = [(-.35, (.5, -.4)), (-1.2, (-.3, .9)), (-.05, (.15, .1))]
def lam_ladder(S, lm, lT): 
    f = lambda m, t: np.abs(m) + (t**2).sum(1); return np.sqrt(np.maximum(f(lm, lT), f(S.km - lm, S.kT - lT)))
def disk(lm, u, ph, c=0.):
    rr = np.sqrt(2 * lm * u); return np.stack([rr * np.cos(ph), rr * np.sin(ph)], 1) + c
def evaluate(case, S, lm, lT, pm=None):
    """-> exact, T_T, T_c, nested, lam"""
    g, tname, v = case
    if g == 'quark':
        t = QT[tname](S); n = t if v == 'code' else PQ(t); r = fixedk('q', S, lm, lT, t, PQ(t), n, 1., pm); return (*r, lam_ladder(S, lm, lT))
    M = targets(S.kT)[tname]; T, N, s = variant(v, M)
    if g == 'ladder': return (*fixedk('g', S, lm, lT, M, T, N, s, pm), lam_ladder(S, lm, lT))
    e, t = box(S, lm, lT, M, T, int(g[-1]), s, pm); return e, t, 0 * e, 0 * e, 0 * lm + S.Q2**.5
def pieces(r): G, T, C, N, lam = r; return np.abs(G - C), np.abs(T - N), np.abs(G - C - T + N), lam
def grid(lms, us=(.02, .1, .25, .45, .6), nph=8):
    a, u, p = np.meshgrid(lms, us, 2 * np.pi * (np.arange(nph) + .37) / nph, indexing='ij'); return a.ravel(), u.ravel(), p.ravel()
def slope(x, y): return np.polyfit(np.log(x), np.log(np.maximum(y, 1e-300)), 1)[0]

def mc(case, S, n, rng, a=.5, b=.5):
    """W(Q) by importance sampling: channels l^- log-uniform (disk at 0 / at k_T) and p1^- log-uniform (same)"""
    lo, hi, qm, U = 1e-9, 1e5 * S.Q2, S.q0[1], .85; nn = n // 4; L1 = np.log(hi / lo); L2 = np.log(qm / 2 / lo); pts = []
    ph = lambda: rng.uniform(0, 2 * np.pi, nn); u = lambda: rng.uniform(0, U, nn)
    cs = [0 * S.kT, S.kT]
    for c in cs:
        l = lo * np.exp(L1 * rng.uniform(size=nn)); pts.append((l, qm - l, disk(l, u(), ph(), c)))
    for c in cs:
        p = lo * np.exp(L2 * rng.uniform(size=nn)); pts.append((qm - p, p, c - disk(p, u(), ph())))
    lm = np.concatenate([p[0] for p in pts]); pm = np.concatenate([p[1] for p in pts]); lT = np.concatenate([p[2] for p in pts]); den = 0
    for c in cs:
        t = ((lT - c)**2).sum(1); den = den + ((lm > lo) & (lm < hi) & (t < 2 * U * lm)) / (lm**2 * L1 * 2 * np.pi * U)
        ok = (pm > lo) & (pm < qm / 2); den = den + ok * (t < 2 * U * np.abs(pm)) / (np.where(ok, pm, 1)**2 * L2 * 2 * np.pi * U)
    co, mx, rem, lam = pieces(evaluate(case, S, lm, lT, pm)); wgt = np.minimum((lam / S.Q2**.5)**a, lam**-b)
    Em = np.maximum(co, mx) * (S.Q2**.5 / lam)**a + rem * lam**b; f = np.where(den > 0, wgt * Em / np.where(den > 0, den, 1) * 4, 0)
    return f.mean(1), f.std(1) / n**.5
QS = np.array([1e2, 1e3, 1e4, 1e5])
def test(case, n=12000):
    lad = case[0] in ('ladder', 'quark'); res = []
    c1 = np.zeros((len(KS), 2, 4)); c2 = c1.copy(); W = c1.copy(); r1 = c1.copy(); r2 = c1.copy(); r3 = c1.copy(); ends = np.zeros((len(KS), 2, 2)); pole = np.zeros((len(KS), 2, 3))
    for ik, (km, kT) in enumerate(KS):
        for iq, Q in enumerate(QS):
            S = Setup(Q, km, kT); lm, u, ph = grid(np.logspace(-3, np.log10(.4 * S.q0[1]), 45)); lT = disk(lm, u, ph)
            co, mx, rem, lam = pieces(evaluate(case, S, lm, lT)); E0 = 1 / (lm * (lm + 1)); cm = np.maximum(co, mx); sel = lam < Q**.5
            if lad: c1[ik, :, iq] = (cm / (lam / Q)**.5 / E0)[:, sel].max(1)
            c2[ik, :, iq] = (rem / np.maximum(lam, 1)**-.5 / E0).max(1)
            z = lambda A, s: (A / E0)[:, s].max(1)
            r1[ik, :, iq] = z(cm if lad else rem, (lm > .3) & (lm < 3)); r2[ik, :, iq] = z(rem, (lm > Q / 3) & (lm < 3 * Q)); r3[ik, :, iq] = z(rem, lm > .03 * S.q0[1])
            W[ik, :, iq] = mc(case, S, n, np.random.default_rng(7))[0]
        S = Setup(1e3, km, kT)
        for j, ls in enumerate((np.logspace(-8, -5, 7), S.q0[1] * np.logspace(1, 4, 7))):
            lm, u, ph = grid(ls, np.linspace(.03, .78, 10), 12); lT = disk(lm, u, ph); ev = evaluate(case, S, lm, lT); rem = pieces(ev)[2]
            D = (rem * lm**2).reshape(2, len(ls), -1).mean(2)
            for i in range(2): ends[ik, i, j] = slope(ls, D[i]) if D[i].max() > 0 else (9 if j == 0 else -9)
            if j == 0:
                for m, A in enumerate((ev[1], ev[3], ev[1] - ev[3])):
                    d = (np.abs(A) * lm**2).reshape(2, len(ls), -1).mean(2)
                    for i in range(2): pole[ik, i, m] = slope(ls, d[i]) if d[i].max() > 0 else 9
    g1 = (c1[..., -1] / np.maximum(c1[..., 0], 1e-300)).max() if lad else 0.; g2 = (c2[..., -1] / c2[..., 0]).max()
    sl_ = lambda A: max(slope(QS, A[i, j]) for i in range(len(KS)) for j in range(2))
    w = sl_(W); e0 = ends[..., 0].min(); e1 = ends[..., 1].max(); p = pole.min((0, 1))
    ok = (g1 < 2, g2 < 2, e0 > .25 and e1 < -.25, w < -.25)
    print(f"{case[0]:7s}{case[1]:7s}{case[2]:5s}| {sl_(r1):6.2f} {sl_(r2):6.2f} {sl_(r3):6.2f} | {e0:6.2f} {e1:6.2f} | {p[0]:6.2f} {p[1]:6.2f} {p[2]:6.2f} | {g1:8.2g} {g2:8.2g} {w:6.2f} | "
          + ''.join('.F'[not o] for o in ok) + ('  PASS' if all(ok) else '  FAIL') + '  ' + ' '.join('%.1e' % t for t in W.max((0, 1))), flush=True)
def validate():
    """traces against gluon_fusion_lib at one exact point; mirror 22* = 11*"""
    import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import gluon_fusion_lib as gl
    S = Setup(30., *KS[0]); lm = np.array([40., 700.]); lT = disk(lm, np.array([.2, .3]), np.array([.4, 2.])); M = targets(S.kT)['d M^-']; e = fixedk('g', S, lm, lT, M, M, M)[0]
    bx = box(S, lm, lT, M, M, 0)[0]; s2 = 2**.5; f = lambda v: np.array([(v[0] + v[1]) / s2, v[2], v[3], (v[0] - v[1]) / s2, 0, 0]); J = np.zeros((4, 3)); J[0, 0] = 1 / s2; J[3, 0] = -1 / s2; J[1, 1] = J[2, 2] = 1; Mc = J @ M @ J.T
    for n in range(2):
        p1m = S.q[1] + S.km - lm[n]; p1T = S.kT - lT[n]; p1 = np.array([p1T @ p1T / 2 / p1m, p1m, *p1T]); p2 = np.array([lT[n] @ lT[n] / 2 / lm[n], lm[n], *lT[n]])
        k = p1 + p2 - np.array([*S.q, 0, 0]); T = gl.traces(f(p1)[None], f(p2)[None], f(k), f(np.array([*S.q, 0, 0])), f(np.array([*S.P, 0, 0])), Mc, 4)
        for i, (a, b) in enumerate(split(S.P, S.q, S.Q2)):
            w = prof(k[0]) / (p1m * lm[n]); v = lambda A, B: (a * T[A, B, 0, 0] + b * T[A, B, 1, 0]) * w
            print(f"  F{i+1}: 11* {e[i, n]/v(0, 0) if v(0,0) else 0:.10f}   12* {bx[i, n]/v(0, 1):.10f}")
if __name__ == '__main__':
    print('validation: this script / gluon_fusion_lib (expect one common constant)'); validate()
    print('exponents: worst over F1, F2 and 3 k.  reg = in Q of sup|.|/E0 at l^- ~ m^2 (ladder max(|coll|,|max|), box |rem|), ~ Qm, ~ Q^2; ends = per-log density at l^- -> 0, inf;')
    print('pole = same at l^- -> 0 of T_T, nested, difference; C1, C2 growth 1e2 -> 1e5; W exponent; flags C1 C2 C3 C4; W at the four Q')
    print('graph  target var  |  R:m    R:Qm   R:Q  |  l->0  l->inf|   T_T   nest   diff |    C1       C2      W   |')
    cases = [('quark', t, v) for t in QT for v in ('code', 'proj')]
    cases += [(g, t, v) for t in ('a iso', 'b lin', 'c gen', 'd M^-') for v in ('V0', 'V0K', 'V1', 'V2') for g in ('ladder', 'box0', 'box1') if g == 'ladder' or v != 'V0K']
    if 'all' not in sys.argv:                                                        # default: about a minute; `all`: 130 s
        cases = [c for c in cases if c[0] in ('quark', 'ladder') or (c[0] == 'box0' and (c[2] != 'V0' or c[1] == 'a iso')) or (c[0] == 'box1' and c[2] == 'V2' and c[1] == 'd M^-')]
    from multiprocessing import Pool
    with Pool(2) as p: p.map(test, cases, chunksize=1)                                # at most 2 processes
