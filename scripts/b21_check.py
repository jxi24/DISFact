#!/usr/bin/env python3
"""B21 check (decision (b), conditional): the hard-region part of the one-loop vertex remainder.

Phase C (the hard part's kinematics after T_H): k = (k+, 0, 0_T), K = k + q = (0, q-, 0_T),
Q^2 = 2 k+ q-; gluon loop l = (l+, l-, l_T), x = l+/k+. Feynman gauge, d = 4, massless.

Integrands are normalized as in H's oracle `scripts/oracle/vertex_lf.py` (branch agent-h-partonic):
after the l- residue at the (k-l)^2 pole (the only upper-half-plane pole for 0 < x < 1), divided
by the tree trace, times k+.  With this normalization vertex_lf gives, at eps = 0,
    T_H Gamma = A/(l_T^2 + Delta) + B/(l_T^2 (l_T^2 + Delta)),
    A = x - 1,  B = -Q^2 (1-x)^2,  Delta = x (1-x) Q^2.

Checks:
 1. T_H Gamma from explicit 4x4 Dirac traces reproduces vertex_lf's A, B (normalization check).
 2. T_H C_c Gamma from Agent I's [RG.11.d8] approxTerm (pair projection gamma-/2 (x) gamma+/2 on the
    vgL / vgR attachment, K-gluon on the gluon with l^mu at the H end, n^nu at the A end, A-H lines
    exact, H lines at l-hat), for both signs sigma of the K-gluon numerator
    g^{mu nu} -> sigma l^mu n^nu/(n.l):  sigma = +1 is Collins (11.5)-(11.6) and Q13;
    sigma = -1 is what [GE.E10b]/[GE.E23a] implement ( s * (-k^mu n^nu/(n.k)) with the Feynman
    term s * g^{mu nu}, s = -i/(k^2+i0) ).
    The collinear limit l_T -> 0 of T_H Gamma must equal that of T_H C_c Gamma.
 3. The l_T-integrated hard part of the remainder, h(x) = int d^2 l_T [T_H(Gamma - s) -
    T_H C_c(Gamma - s)], with s = A/(l_T^2 + mu^2) and s_c = B_c/(l_T^2 + mu^2) the large-l_T
    subtractions (no degree-0/odd terms in phase C; the compensator is bounded in x and does not
    change the endpoint), against the closed form pi (1-x)^2/x * log(mu^2/Delta): x h(x) ~ log x as
    x -> 0, so h is not integrable at l+ -> 0.
 4. The collinear term C_c(Gamma - s) at a real, off-shell target leg (closed form checked against
    traces): its log(1/x)/x cancels the hard part's, leaving x [C_c + hard] -> pi log(|k^2|/Q^2), a
    pure 1/x that Gamma matches only for x >> K+/k+.
 5. The hard kinematics of the implemented 4-d evaluator ([RG.11.d5] keeps k+, [GE.E14] fixes k- by
    the exact cut): K-hat = (K+, q-, 0_T) is off shell, and the H factor of C_c Gamma has a pole
    K+/(K+ - l+) at l+ = K+.
Run: python3 -I scripts/b21_check.py  (pure Python, < 1 s)
"""
import math, cmath

# ---------------- Dirac matrices (Dirac representation), metric (+,-,-,-) ----------------
I2 = [[1, 0], [0, 1]]
sx = [[0, 1], [1, 0]]
sy = [[0, -1j], [1j, 0]]
sz = [[1, 0], [0, -1]]


def block(a, b, c, d):
    """the 4x4 matrix [[a, b], [c, d]] of 2x2 blocks"""
    return [[(a if r < 2 and col < 2 else b if r < 2 else c if col < 2 else d)[r % 2][col % 2]
             for col in range(4)] for r in range(4)]


Z2 = [[0, 0], [0, 0]]
mI2 = [[-1, 0], [0, -1]]
G0 = block(I2, Z2, Z2, mI2)
G = [G0] + [block(Z2, s, [[-v for v in row] for row in s], Z2) for s in (sx, sy, sz)]
ETA = [1, -1, -1, -1]
ID = [[1 if i == j else 0 for j in range(4)] for i in range(4)]


def mm(*ms):
    r = ms[0]
    for m in ms[1:]:
        r = [[sum(r[i][k] * m[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    return r


def madd(a, b, ca=1, cb=1):
    return [[ca * a[i][j] + cb * b[i][j] for j in range(4)] for i in range(4)]


def tr(m):
    return sum(m[i][i] for i in range(4))


def cart(v):
    """light-cone (v+, v-, v1, v2) -> Cartesian contravariant (v0, v1, v2, v3)."""
    p, m, a, b = v
    return (p + m) / math.sqrt(2), a, b, (p - m) / math.sqrt(2)


def slash(v):
    c = cart(v)
    r = [[0] * 4 for _ in range(4)]
    for mu in range(4):
        r = madd(r, G[mu], 1, ETA[mu] * c[mu])
    return r


def dot(v, w):
    return v[0] * w[1] + v[1] * w[0] - v[2] * w[2] - v[3] * w[3]


def sub(v, w):
    return tuple(a - b for a, b in zip(v, w))


GP = slash((0, 1, 0, 0))   # gamma^+ = n-slash, n = (0, 1, 0_T)  (a-slash = a+ g- + a- g+ - ...)
GM = slash((1, 0, 0, 0))   # gamma^- = nbar-slash
HALF_GM = [[v / 2 for v in row] for row in GM]
HALF_GP = [[v / 2 for v in row] for row in GP]

# ---------------- kinematics ----------------
KP = 1.0
Q2 = 10.0
QM = Q2 / (2 * KP)
k = (KP, 0.0, 0.0, 0.0)
K = (0.0, QM, 0.0, 0.0)
n = (0.0, 1.0, 0.0, 0.0)


def loop(x, lT):
    lp = x * KP
    lm = -lT ** 2 / (2 * (KP - lp))        # the (k-l)^2 = 0 pole
    return (lp, lm, lT, 0.0)


TB = sum(ETA[r] * tr(mm(slash(K), G[r], slash(k), G[r])) for r in range(4))


def gamma_TH(x, lT):
    """T_H Gamma after the l- residue, vertex_lf normalization."""
    l = loop(x, lT)
    Kl, kl = slash(sub(K, l)), slash(sub(k, l))
    T = 0
    for m in range(4):
        for r in range(4):
            T += ETA[m] * ETA[r] * tr(mm(slash(K), G[m], Kl, G[r], kl, G[m], slash(k), G[r]))
    D1 = dot(l, l)
    D3 = dot(sub(K, l), sub(K, l))
    return (T / (D1 * D3) / (-2 * (KP - l[0]))) / TB * KP


def gamma_THC(x, lT, sigma):
    """T_H C_c Gamma after the l- residue, same normalization ([RG.11.d8], sign sigma)."""
    l = loop(x, lT)
    lhat = (l[0], 0.0, 0.0, 0.0)
    Klh = slash(sub(K, lhat))
    H = 0
    for r in range(4):
        H += ETA[r] * tr(mm(G[r], slash(K), slash(l), Klh, G[r], HALF_GM))
    A = tr(mm(HALF_GP, slash(sub(k, l)), slash(n), slash(k)))
    T = sigma / dot(n, l) * H * A
    D1 = dot(l, l)
    D3h = dot(sub(K, lhat), sub(K, lhat))
    return (T / (D1 * D3h) / (-2 * (KP - l[0]))) / TB * KP


def closed_AB(x, lT):
    A = x - 1
    B = -Q2 * (1 - x) ** 2
    D = x * (1 - x) * Q2
    return A / (lT ** 2 + D) + B / (lT ** 2 * (lT ** 2 + D))


print("1. T_H Gamma: explicit traces vs vertex_lf (A, B)")
for x, lT in [(0.3, 0.7), (0.05, 2.0), (0.8, 0.1)]:
    g = gamma_TH(x, lT)
    print("   x=%.2f lT=%.2f  traces %.12g%+.1ei   closed %.12g" % (x, lT, g.real, g.imag,
                                                                     closed_AB(x, lT)))

print("2. collinear limit l_T^2 * integrand at l_T -> 0; expected B/Delta = -(1-x)/x")
for x in (0.1, 0.4, 0.7):
    lT = 1e-4
    g = gamma_TH(x, lT) * lT ** 2
    cp = gamma_THC(x, lT, +1) * lT ** 2
    cm = gamma_THC(x, lT, -1) * lT ** 2
    print("   x=%.1f  T_H Gamma %.8f   T_H C_c Gamma: sigma=+1 %.8f  sigma=-1 %.8f   -(1-x)/x=%.8f"
          % (x, g.real, cp.real, cm.real, -(1 - x) / x))
    # T_H C_c Gamma is exactly B_c/l_T^2 (scaleless): check at a large l_T too
    lT2 = 5.0
    print("          sigma=+1 at l_T=5: l_T^2 * T_H C_c Gamma = %.8f" % (gamma_THC(x, lT2, 1) *
                                                                        lT2 ** 2).real)


# ---------------- 3. the l_T-integrated hard part of the remainder ----------------
MU2 = 1.0


def h_numeric(x, sigma=+1):
    """int d^2 l_T [T_H(Gamma - s) - T_H C_c(Gamma - s)], radial Gauss-Legendre in log l_T."""
    A = x - 1
    Bc = -(1 - x) / x      # coefficient of the (scaleless) T_H C_c Gamma = B_c / l_T^2
    nodes, weights = gauss_legendre(200)
    a, b = math.log(1e-9), math.log(1e7)
    tot = 0.0
    for t, w in zip(nodes, weights):
        u = 0.5 * (b - a) * t + 0.5 * (b + a)
        lT = math.exp(u)
        f = (gamma_TH_fast(x, lT) - A / (lT ** 2 + MU2)) - \
            (sigma * Bc / lT ** 2 - sigma * Bc / (lT ** 2 + MU2))
        tot += w * 0.5 * (b - a) * 2 * math.pi * lT * f * lT   # d^2 l_T = 2 pi lT dlT, dlT = lT du
    return tot


def gamma_TH_fast(x, lT):
    return closed_AB(x, lT)


def gauss_legendre(N):
    xs, ws = [], []
    for i in range(1, N + 1):
        z = math.cos(math.pi * (i - 0.25) / (N + 0.5))
        for _ in range(100):
            p1, p2 = 1.0, 0.0
            for j in range(1, N + 1):
                p1, p2 = ((2 * j - 1) * z * p1 - (j - 1) * p2) / j, p1
            pp = N * (z * p1 - p2) / (z * z - 1)
            z1 = z
            z = z1 - p1 / pp
            if abs(z - z1) < 1e-15:
                break
        xs.append(z)
        ws.append(2 / ((1 - z * z) * pp * pp))
    return xs, ws


print("3. h(x) = int d^2 l_T [T_H(Gamma - s) - T_H C_c(Gamma - s)]  (sigma = +1)")
print("   closed form pi (1-x)^2/x log(mu^2/(x(1-x)Q^2)); x h(x) vs log x")
for x in (1e-1, 1e-2, 1e-3, 1e-4, 1e-5):
    hn = h_numeric(x)
    hc = math.pi * (1 - x) ** 2 / x * math.log(MU2 / (x * (1 - x) * Q2))
    print("   x=%.0e  h=%.6e  closed=%.6e  x*h=%.6f  pi*log(mu^2/(x Q^2))=%.6f"
          % (x, hn, hc, x * hn, math.pi * math.log(MU2 / (x * Q2))))
print("   => x h(x) ~ pi log(1/x): int_0 h(x) dx diverges (log^2) at l+ -> 0.")


# ---------------- 4. the collinear term at a real (off-shell) target leg ----------------
# C_c Gamma at real k: A-side exact at k (k^2 < 0), H at k-hat (Collins's on-shell hard kinematics,
# so that the H factor is exactly -tree by the Ward identity).  The A-side trace with a target
# matrix T = k+ gamma^- (the good component, T_H T = T) does not depend on k-, k_T, so after the
# residue at the (k-l)^2 pole: C_c Gamma(k) = -((1-x)/x) / ((l_T - x k_T)^2 + x(1-x)|k^2|).
kr = (KP, -0.2, 0.3, 0.0)                  # k^2 = 2 k+ k- - k_T^2 = -0.49
k2 = abs(dot(kr, kr))


def gamma_C_real(x, lT, phi=0.7, sigma=+1):
    lp = x * KP
    lTv = (lT * math.cos(phi), lT * math.sin(phi))
    # (k-l)^2 = 0 pole in l-
    kmT = (kr[2] - lTv[0], kr[3] - lTv[1])
    lm = kr[1] - (kmT[0] ** 2 + kmT[1] ** 2) / (2 * (KP - lp))
    l = (lp, lm, lTv[0], lTv[1])
    lhat = (lp, 0.0, 0.0, 0.0)
    H = 0
    for r in range(4):
        H += ETA[r] * tr(mm(G[r], slash(K), slash(l), slash(sub(K, lhat)), G[r], HALF_GM))
    T = [[KP * v for v in row] for row in GM]
    A = tr(mm(HALF_GP, slash(sub(kr, l)), slash(n), T))
    num = sigma / dot(n, l) * H * A
    return (num / (dot(l, l) * dot(sub(K, lhat), sub(K, lhat))) / (-2 * (KP - lp))) / TB * KP


print("4. C_c Gamma at a real target leg (k^2 = %.2f): traces vs closed form" % -k2)
for x, lT, phi in [(0.2, 0.5, 0.7), (0.01, 0.05, 2.0), (0.6, 3.0, -1.0)]:
    lTv = (lT * math.cos(phi), lT * math.sin(phi))
    cf = -((1 - x) / x) / ((lTv[0] - x * kr[2]) ** 2 + (lTv[1] - x * kr[3]) ** 2 + x * (1 - x) * k2)
    print("   x=%.2f lT=%.2f  traces %.10g   closed %.10g" % (x, lT, gamma_C_real(x, lT, phi).real, cf))
print("   l_T-integrated, with s_c: int d^2l_T [C_c Gamma - s_c] = -pi (1-x)/x log(mu^2/(x(1-x)|k^2|))")
print("   sum with the hard part h(x): x * [C_c + T_H(1 - C_c)] -> pi log(|k^2|/Q^2) as x -> 0")
for x in (1e-2, 1e-4, 1e-6):
    cc = -math.pi * (1 - x) / x * math.log(MU2 / (x * (1 - x) * k2))
    hh = math.pi * (1 - x) ** 2 / x * math.log(MU2 / (x * (1 - x) * Q2))
    print("   x=%.0e  x*(C_c + hard) = %.6f   pi log(|k^2|/Q^2) = %.6f" % (x, x * (cc + hh),
                                                                          math.pi * math.log(k2 / Q2)))
print("   (Gamma itself is cut off below x ~ K+/k+ by the real kinematics, so the per-graph")
print("    remainder keeps ~ pi log(Q^2/|k^2|)/x there: not integrable at l+ -> 0.)")


# ---------------- 5. the 4-d evaluator's hard kinematics ----------------
# [RG.11.d5] momProj keeps k+ (k-hat = (k+, 0, 0_T)) and [GE.E14] fixes k- by the exact cut, so the
# hard final quark is K-hat = (K+, q-, 0_T) with K+ = k+ + q+ > 0, off shell by 2 K+ q-.  Then the
# Ward identity in C_c Gamma leaves K-hat^2 / (K-hat - l-hat)^2 = K+/(K+ - l+): a pole at l+ = K+.
print("5. H factor of C_c Gamma with K-hat = (K+, q-, 0_T), K+ = 0.01 (relative to the tree)")
Kp5 = 0.01
Kh5 = (Kp5, QM, 0.0, 0.0)
tree5 = sum(ETA[r] * tr(mm(G[r], slash(Kh5), G[r], HALF_GM)) for r in range(4))
for dlt in (1e-3, 1e-4, 1e-5, -1e-5):
    lp = Kp5 - dlt
    l = (lp, -0.3, 0.4, 0.1)
    lh = (lp, 0.0, 0.0, 0.0)
    H = sum(ETA[r] * tr(mm(G[r], slash(Kh5), slash(l), slash(sub(Kh5, lh)), G[r], HALF_GM))
            for r in range(4))
    v = (H / dot(sub(Kh5, lh), sub(Kh5, lh)) / tree5).real
    print("   K+ - l+ = %+.0e   H/((K-l)^2 tree) = %.6g   (K+ - l+) * that = %.6g   (K+ = %.2g)"
          % (dlt, v, dlt * v, Kp5))
print("   => C_c Gamma ~ K+/(K+ - l+) in the 4-d evaluator: not integrable in l+ at l+ = K+.")
