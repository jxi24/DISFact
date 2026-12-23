"""B67, rungs N1c-tt and N1e: closed form of the UV coefficient A0 of the N1 vertex chain (eps = 0, d = 4, xi = 1).

Conventions of [R.15a.3.E.h2y24f]/[h2y25e]: lines n = a, b, g with momentum p_n = s_n K_n, K_n = l + R_n, s_n = +-1 the coefficient
of the loop u, R_n = (r_n, M_n, rho_n) (plus, minus, perp), y_n = l^- + M_n, S = i0 sign of the side (Left +1, Right -1);
    x_n = S y_n,  r_n,  E_n = S |v + rho_n|^2,  numerator vertexNum = -2 pslash_a V pslash_b.
Closed form (r = the line alone on its side, j runs over the two others; no k^+ or l_T integral left):
    A0 = s_a s_b i pi sgn(y_r)/prod_j(M_j - M_r) * [ e nVn + y_b n V n' + y_a n' V n + n V W_b + W_a V n + y_r (g1 V g1 + g2 V g2) ]
    n = slash(1,0,0), n' = slash(0,1,0), W_c = slash(0, 0, rho_c - rho_r + y_r sum_j G_j), G_j = (rho_j - rho_r)/(M_j - M_r),
    e = r_a + r_b - 2 r_r + sum_j (|rho_j - rho_r|^2/2 - y_j (r_j - r_r))/(M_j - M_r) + y_r (|G_1|^2 + |G_2|^2 + G_1.G_2);
    A0 = 0 if all y_n have one sign.   N1e: int dl^- A0 = i pi s_a s_b V.
(1) A0 against the large-tt fit of the angle average of loneValue [h2y19f] at eta = 0, transliterated by hand from the Lean text
    (numPoly/vertexCoeff/lfPole/residue), 40 digits: all 6 mixed sign regions, S = +-1, all s_n, V = gamma^mu;
    also the two unmixed regions, and the bound tt^2 |G - G0 - A0/tt|.
(2) int dl^- A0 numerically (A0 is affine in l^- between the points -M_n, so the midpoint rule is exact).
(3) the same symbolically: coefficient of every Dirac structure, for all 6 orders of the M_n.
Not the Lean evaluator: no T, no trace, no finite-eta limit.
"""
import itertools, random
import mpmath as mp
import sympy as sp

mp.mp.dps = 40
random.seed(7)
I = mp.mpc(0, 1)


def M4(rows): return mp.matrix(rows)
def kron(a, b): return M4([[a[i][j]*b[k][l] for j in range(2) for l in range(2)] for i in range(2) for k in range(2)])


s0, sx, sy, sz = [[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]
G = [kron(sz, s0)] + [kron([[0, 1], [-1, 0]], t) for t in (sx, sy, sz)]      # Dirac representation, upper index
R2 = mp.sqrt(2)


def slash(p, m, t):
    return G[0]*((p + m)/R2) - G[3]*((p - m)/R2) - G[1]*t[0] - G[2]*t[1]


N, NB = slash(1, 0, (0, 0)), slash(0, 1, (0, 0))
norm = lambda A: max(abs(z) for z in A)


def lone_value(x, r, E, c):
    """loneValue [h2y19f] at eta = 0; c = three matrices; lfPole = E/(2x) - r."""
    z = [E[j]/(2*x[j]) - r[j] for j in range(3)]
    def res(j):
        k, l = [i for i in range(3) if i != j]
        return (c[0] + c[1]*z[j] + c[2]*z[j]**2)/((z[j] - z[k])*(z[j] - z[l]))
    neg, pos = [j for j in range(3) if x[j] < 0], [j for j in range(3) if not x[j] < 0]
    tot = mp.zeros(4)
    if len(neg) <= 1:
        for j in neg: tot += res(j)
    else:
        tot = c[2].copy()
        for j in pos: tot -= res(j)
    return tot*(2*mp.pi*I/(8*x[0]*x[1]*x[2]))


def vnum(A, V, B): return 2*(A*B*V) - 2*(V*B*A) - 2*(B*V*A)


def shell(S, s, r, y, rho, V, tt, nphi=16):
    """(2 pi)^-1 int dphi loneValue at |v|^2 = tt, sigma = 0."""
    out = mp.zeros(4)
    for i in range(nphi):
        ph = 2*mp.pi*(i + mp.mpf(1)/3)/nphi
        v = (mp.sqrt(tt)*mp.cos(ph), mp.sqrt(tt)*mp.sin(ph))
        t = [(v[0] + q[0], v[1] + q[1]) for q in rho]
        A0, B0 = (s[n]*slash(r[n], y[n], t[n]) for n in (0, 1))
        A1, B1 = s[0]*N, s[1]*N
        c = [vnum(A0, V, B0), vnum(A1, V, B0) + vnum(A0, V, B1), vnum(A1, V, B1)]
        out += lone_value([S*a for a in y], r, [S*(q[0]**2 + q[1]**2) for q in t], c)
    return out/nphi


def lone(y):
    pos, neg = [j for j in range(3) if y[j] > 0], [j for j in range(3) if y[j] < 0]
    return None if not pos or not neg else (pos if len(pos) == 1 else neg)[0]


def coeffs(k, r, y, rho):
    """(prefactor/(i pi) without the sign, e, W_a, W_b) for the lone line k; works for sympy too."""
    js = [j for j in range(3) if j != k]
    d = {j: y[j] - y[k] for j in js}
    g = [[(rho[j][i] - rho[k][i])/d[j] for i in (0, 1)] for j in js]
    e = r[0] + r[1] - 2*r[k] + sum((sum((rho[j][i] - rho[k][i])**2 for i in (0, 1))/2 - y[j]*(r[j] - r[k]))/d[j] for j in js) \
        + y[k]*sum(g[0][i]**2 + g[1][i]**2 + g[0][i]*g[1][i] for i in (0, 1))
    W = [[rho[c][i] - rho[k][i] + y[k]*(g[0][i] + g[1][i]) for i in (0, 1)] for c in (0, 1)]
    return 1/(d[js[0]]*d[js[1]]), e, W[0], W[1]


def closed(s, r, y, rho, V):
    k = lone(y)
    if k is None: return mp.zeros(4)
    p, e, Wa, Wb = coeffs(k, r, y, rho)
    br = e*(N*V*N) + y[1]*(N*V*NB) + y[0]*(NB*V*N) + N*V*slash(0, 0, Wb) + slash(0, 0, Wa)*V*N + y[k]*(G[1]*V*G[1] + G[2]*V*G[2])
    return br*(s[0]*s[1]*I*mp.pi*mp.sign(y[k])*p)


def rnd(a=2): return mp.mpf(random.randint(-10**6*a, 10**6*a))/10**6


def part1():
    print("(1) sign region (a,b,g)   max rel. deviation of A0 (S, s_n, mu)    max tt^2|G-G0-A0/tt| at tt = 1e3, 1e4, 1e5")
    base = [mp.mpf(10)**8*2**i for i in range(5)]
    vm = mp.matrix([[t**-j for j in range(5)] for t in base])**-1
    worst = 0
    for sg in itertools.product((1, -1), repeat=3):
        y = [q*(mp.mpf(3)/10 + abs(rnd())) for q in sg]
        dev, rem = 0, [0, 0, 0]
        for S in (1, -1):
            for s in itertools.product((1, -1), repeat=2):          # s_g does not enter the numerator, x, r or E
                r, rho = [rnd() for _ in range(3)], [(rnd(), rnd()) for _ in range(3)]
                for mu in range(4):
                    F = [shell(S, s, r, y, rho, G[mu], t) for t in base]
                    fit = [sum((F[j]*vm[i, j] for j in range(5)), mp.zeros(4)) for i in (0, 1)]
                    C = closed(s, r, y, rho, G[mu])
                    dev = max(dev, norm(fit[1] - C)/max(1, norm(C)))
                    if mu == 0:
                        for i, t in enumerate((10**3, 10**4, 10**5)):
                            rem[i] = max(rem[i], t**2*norm(shell(S, s, r, y, rho, G[mu], mp.mpf(t)) - fit[0] - C/t))
        worst = max(worst, dev)
        print("   ", sg, mp.nstr(dev, 3), "  ", [mp.nstr(q, 4) for q in rem], flush=True)
    return worst


def part2():
    print("(2) int dl^- A0 - i pi s_a s_b V, all mu, all 6 orders of M_n, random r_n, rho_n")
    worst = 0
    for perm in itertools.permutations(range(3)):
        lv = sorted(rnd() for _ in range(3)); M = [lv[i] for i in perm]
        r, rho = [rnd() for _ in range(3)], [(rnd(), rnd()) for _ in range(3)]
        pts = sorted(-m for m in M)
        for s in itertools.product((1, -1), repeat=2):
            for mu in range(4):
                tot = mp.zeros(4)
                for lo, hi in zip(pts, pts[1:]):
                    tot += (hi - lo)*closed(s, r, [(lo + hi)/2 + m for m in M], rho, G[mu])
                worst = max(worst, norm(tot - I*mp.pi*s[0]*s[1]*G[mu]))
    print("    largest deviation", mp.nstr(worst, 3))
    return worst


def part3():
    print("(3) symbolic integrals of the coefficients of [nVn, W_a, W_b (2 components), nVn' (y_b), n'Vn (y_a), gVg (y_r)] / (i pi s_a s_b)")
    r = sp.symbols('r0:3'); rho = [sp.symbols(f'u{n} w{n}') for n in range(3)]; m0, d1, d2 = sp.symbols('m0 d1 d2', positive=True)
    ok = True
    for perm in itertools.permutations(range(3)):
        lv = [m0, m0 + d1, m0 + d1 + d2]; M = [lv[i] for i in perm]
        top, mid, bot = perm.index(2), perm.index(1), perm.index(0)
        tot = [0]*8
        # l^- from -M_top to -M_mid: only `top` positive; from -M_mid to -M_bot: only `bot` negative
        for k, sg, a, b in ((top, 1, -M[top], -M[mid]), (bot, -1, -M[mid], -M[bot])):
            y = [(a + b)/2 + q for q in M]
            p, e, Wa, Wb = coeffs(k, r, y, rho)
            tot = [t + sg*p*(b - a)*c for t, c in zip(tot, [e, *Wa, *Wb, y[1], y[0], y[k]])]
        tot = [sp.simplify(t) for t in tot]
        ok &= tot == [0]*5 + [-sp.Rational(1, 2)]*2 + [sp.Rational(1, 2)]
        print("    order", perm, tot, flush=True)
    d = max(norm(-(N*V*NB + NB*V*N)/2 + (G[1]*V*G[1] + G[2]*V*G[2])/2 - V) for V in G)
    print("    -(nVn' + n'Vn)/2 + (g1Vg1 + g2Vg2)/2 = V: deviation", mp.nstr(d, 3))
    return ok and d < 1e-30


if __name__ == "__main__":
    a = part1(); b = part2(); c = part3()
    print("PASS" if a < 1e-15 and b < 1e-30 and c else "FAIL")
