"""B67 / N1c-eta, N1c-tt at xi = 1 (B103 (D)): the N1 vertex chain with a rough Hoelder target factor.

Lines i = 0 (gluon l), 1 (k - l), 2 (k + q - l): plus y_i = x_i - l+, minus m_i - l-, x = (0, k+, k+ + q+),
m = (0, w, w + q-), D_i = 2 y_i (m_i - l-) - t_i + i eta.  Damped l- value [LF.27a] = 2 pi i * (residues in the upper
half plane, y_i > 0).  One line r is alone on its side; closing on it leaves 1/(E_rj E_rk) plus an arc constant.
Numerator gamma^rho (k+q-l)slash Jslash (k-l)slash gamma_rho with explicit d = 6 gamma matrices, l_eps^2 = sigma tt along
the 5th direction (even part), contracted with a random matrix.  Target factor (after its k'- integral):
T(w) = (1 + sum_n 2^(-n al) cos(2^n w + th_n)) exp(-(w/L)^2/2): lacunary, no better than Hoelder al at any w.
The w = k- integral is exact (Faddeeva function); only the phi average is numerical (trapezoid).
(0) lone-pole form against the sum over the upper half plane, every sign region
(i) eta -> 0+   (ii) |G_eta(s) - G_eta(0)| <= C s^be, be = al/2   (iv) R = G - G0 - A/tt: tt^2 |R(s) - R(0)| <= C s^be
"""
import numpy as np


def _weideman(N=64):
    M = 2*N; k = np.arange(-M+1, M); L = (N/2**.5)**.5; t = L*np.tan(k*np.pi/M/2)
    f = np.concatenate([[0], np.exp(-t*t)*(L*L+t*t)]); a = np.real(np.fft.fft(np.fft.fftshift(f)))/(2*M)
    return L, a[1:N+1][::-1]
_L, _a = _weideman()
def wofz(z):
    """Faddeeva function for Im z >= 0 (Weideman 1994)."""
    d = _L - 1j*z; return 2*np.polyval(_a, (_L+1j*z)/d)/d**2 + np.pi**-.5/d
rng = np.random.default_rng(3)
s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1])
def kr(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
E = [kr(sx, s0, s0), kr(sy, s0, s0), kr(sz, sx, s0), kr(sz, sy, s0), kr(sz, sz, sx), kr(sz, sz, sy)]
g = [E[0]] + [1j*e for e in E[1:]]                       # g0^2 = 1, gi^2 = -1; index 3 = z, 1, 2 = perp, 4 = extra
met = np.array([1., -1, -1, -1, -1, -1])
gp, gm = (g[0]+g[3])/2**.5, (g[0]-g[3])/2**.5            # vslash = v+ gm + v- gp - v_i g_i
con = lambda M: sum(met[r]*g[r] @ M @ g[r] for r in range(6))
J = sum(c*x for c, x in zip(rng.normal(size=4), (gp, gm, g[1], g[2])))
Gam = rng.normal(size=(8, 8))
B = [gm, gp, -g[1], -g[2], -g[4]]                        # components (+, -, 1, 2, extra)
C = np.array([[np.trace(Gam @ con(b2 @ J @ b1)) for b1 in B] for b2 in B])   # N = p2^a C_ab p1^b
qm, kT = 1.3, np.array([.5, -.2])


def poly_num(p2, p1, ex):
    """p2, p1 = (plus, minus as coefficients (const, w), perp x, perp y); returns the coefficients in w."""
    out = [0, 0, 0]
    def add(c, a, b):
        for i, x in enumerate(a):
            for j, y in enumerate(b): out[i+j] = out[i+j] + c*x*y
    P2 = [(p2[0],), p2[1], (p2[2],), (p2[3],)]; P1 = [(p1[0],), p1[1], (p1[2],), (p1[3],)]
    for a in range(4):
        for b in range(4): add(C[a, b], P2[a], P1[b])
    out[0] = out[0] + C[4, 4]*ex
    return out


class Tgt:
    def __init__(s, al, L, nmax=22):
        n = np.arange(nmax); th = rng.uniform(0, 6.28, nmax)
        s.L = L; s.om = np.concatenate([[0.], 2.**n, -2.**n]); a = 2.**(-n*al)/2
        s.c = np.concatenate([[1.], a*np.exp(1j*th), a*np.exp(-1j*th)])
        h = L*(2*np.pi)**.5*np.exp(-(s.om*L)**2/2)
        s.M = [(s.c*h).sum(), (s.c*h*1j*s.om*L*L).sum()]  # moments 0, 1
    def cauchy(s, z):
        """int T(w)/(w - z) dw, Im z != 0."""
        r = np.zeros(z.shape, complex); up = z.imag > 0
        for om, c in zip(s.om, s.c):
            Z = z/s.L - 1j*om*s.L; o = Z.imag > 0
            v = np.where(o, 1, -1)*1j*np.pi*wofz(np.where(o, Z, -Z)/2**.5)*np.exp(-(om*s.L)**2/2)
            x = up != o                                       # contour shift crosses the pole
            v[x] += 2j*np.pi*np.where(up, 1, -1)[x]*np.exp(-(z[x]/s.L)**2/2 + 1j*om*z[x])
            r += c*v
        return r
    def integ(s, co, z):
        """int T(w) (co0 + co1 w + co2 w^2)/(w - z) dw"""
        return (co[0]+co[1]*z+co[2]*z*z)*s.cauchy(z) + (co[1]+co[2]*z)*s.M[0] + co[2]*s.M[1]


def setup(x, lp, tt, sig, phi, eta):
    y = np.array(x) - lp; u = (tt*(1-sig))**.5; vx, vy = u*np.cos(phi), u*np.sin(phi)
    t0 = tt + 0*phi; t1 = tt - 2*(kT[0]*vx+kT[1]*vy) + kT@kT
    return y, vx, vy, [t0 - 1j*eta, t1 - 1j*eta, t1 - 1j*eta]
mc, mw = np.array([0, 0, qm]), np.array([0, 1, 1])       # m_i = mc + mw w


def numer(y, vx, vy, lc, lw, ex):                        # l- = lc + lw w
    mk = lambda i: (y[i], (mc[i]-lc, mw[i]-lw), kT[0]-vx, kT[1]-vy)
    return poly_num(mk(2), mk(1), ex)


def shell(T, x, lp, tt, sig, eta, nphi):
    phi = 2*np.pi*(np.arange(nphi)+.5)/nphi
    y, vx, vy, t = setup(x, lp, tt, sig, phi, eta)
    arc = -2j*np.pi*C[1, 1]/(8*y[0]*y[1]*y[2])*1.        # 2 pi i * coefficient of 1/l-
    pos = [i for i in range(3) if y[i] > 0]; neg = [i for i in range(3) if y[i] < 0]
    if not pos: return 0j
    if not neg: return arc*T.M[0]
    r, sg, cst = (pos[0], 1, 0) if len(pos) == 1 else (neg[0], -1, arc)
    j, k = [i for i in range(3) if i != r]
    co = numer(y, vx, vy, mc[r]-t[r]/(2*y[r]), mw[r], sig*tt)
    pre = sg*2j*np.pi/(-2*y[r]*2*y[j]*2*y[k])
    e = lambda i: (mc[i]-mc[r] + t[r]/(2*y[r]) - t[i]/(2*y[i]), mw[i]-mw[r])
    (cj, wj), (ck, wk) = e(j), e(k)
    if wj and wk:
        zj, zk = -cj/wj, -ck/wk
        val = (T.integ(co, zj)-T.integ(co, zk))/(zj-zk)/(wj*wk)
    else:
        if wk: (cj, wj), (ck, wk) = (ck, wk), (cj, wj)
        val = T.integ(co, -cj/wj)/wj/ck
    return cst*T.M[0] + (pre*val).mean()


def check0(x, lp):
    tt, sig, eta, w = 40., .3, .2, .7; phi = np.array([.9])
    y, vx, vy, t = setup(x, lp, tt, sig, phi, eta); m = mc + mw*w
    pol = [m[i]-t[i]/(2*y[i]) for i in range(3)]
    def res(r):
        co = numer(y, vx, vy, pol[r], 0, sig*tt); N = co[0]+co[1]*w+co[2]*w*w
        d = [2*y[i]*(m[i]-pol[r])-t[i] for i in range(3) if i != r]
        return N/(d[0]*d[1])/(-2*y[r])
    R = [res(i) for i in range(3)]; up = sum([R[i] for i in range(3) if y[i] > 0], 0*R[0]); tot = sum(R)
    return abs(tot + C[1, 1]/(8*y[0]*y[1]*y[2]))[0]/max(abs(z)[0] for z in R), abs(up)[0]


# (k+, k+ + q+) : all orders of (0, k+, k+ + q+) with q+ < 0; l+ in each interval
print("wofz: %.1e" % abs(wofz(np.array([1j, 1+1j, 3+.01j])) - [.427583576155807, .304744205256913+.208218938202832j,
      np.nan]).__getitem__(slice(0, 2)).max())
T0 = Tgt(.3, 2., 5); W = np.linspace(-30, 30, 2000001); z0 = np.array([.7-.01j, .7+.01j])   # exact against quadrature
TW = sum(c*np.exp(1j*o*W) for o, c in zip(T0.om, T0.c))*np.exp(-(W/2)**2/2)
print("Cauchy integral: %.1e" % max(abs((TW/(W-z)).sum()*(W[1]-W[0]) - v) for z, v in zip(z0, T0.cauchy(z0))))
regs = []
for x in ((0, .7, .3), (0, .3, -.2), (0, -.2, -.6)):
    s = sorted(x)
    for lp in (s[0]-.35, s[0]+.4*(s[1]-s[0]), s[1]+.4*(s[2]-s[1]), s[2]+.3): regs.append((x, lp))
print("(0) sum of the residues + coefficient of 1/l- (relative), 12 regions: max %.1e" % max(check0(*r)[0] for r in regs))
sgs = [1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, .1, .3, .6, .9, .999, 1.]
for al in (.2, .5):
    be = al/2; T = Tgt(al, 100.)
    print(f"alpha = {al}, be = {be}; T width 100; pole at |k-| ~ tt")
    print("  x=(k+,k'+)   l+     lone |G|     (i) max_s |dG| eta=1e-3,1e-5,1e-7   (ii) max C: tt=8, 30   (iv) max tt^2|dR|/s^be, tt=30,100,300,1e3,3e3,1e4")
    for x, lp in regs:
        y = np.array(x)-lp
        if (y > 0).all() or (y < 0).all(): continue
        lone = [i for i in range(3) if (y[i] > 0) == ((y > 0).sum() == 1)][0]
        G = {(e, s): shell(T, x, lp, 30., s, e, 1024) for e in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8) for s in sgs+[0.]}
        ci = [max(abs(G[e, s]-G[e/10 if (e/10, s) in G else min((k[0] for k in G), key=lambda z: abs(z-e/10)), s])
                  for s in sgs+[0.]) for e in (1e-3, 1e-5, 1e-7)]
        c8 = max(abs(shell(T, x, lp, 8., s, e, 1024)-shell(T, x, lp, 8., 0., e, 1024))/s**be for e in (1e-2, 1e-5, 1e-8) for s in sgs)
        c30 = max(abs(G[e, s]-G[e, 0.])/s**be for e in (1e-2, 1e-4, 1e-6, 1e-8) for s in sgs)
        big = np.array([2e4, 4e4, 8e4, 1.6e5, 3.2e5]); V = np.vander(1/big, 5, increasing=True)
        fit = {s: np.linalg.solve(V, [shell(T, x, lp, b, s, 1e-8, 64) for b in big]) for s in sgs+[0.]}
        civ = []
        for tt in (30., 100., 300., 1e3, 3e3, 1e4):
            R = {s: shell(T, x, lp, tt, s, 1e-8, 1024)-fit[s][0]-fit[s][1]/tt for s in sgs+[0.]}
            civ.append(max(tt**2*abs(R[s]-R[0.])/s**be for s in sgs))
        print(f"  {x[1:]!s:12} {lp:6.2f}  {lone}  {abs(G[1e-8, 0.]):8.3g}  ", " ".join(f"{c:8.1e}" for c in ci),
              f"   {c8:8.3g} {c30:8.3g}   ", " ".join(f"{c:8.3g}" for c in civ))
