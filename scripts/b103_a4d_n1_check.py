"""B103 / N1c for the B99 (A-4d) form of [GE.E30b] (fixed l-, free plus components), xi = 1.

Lines i = 0 (gluon l), 1 (k - l), 2 (p - l), p = k + q: fixed minus mu_i = (0, k-, p-)_i - l-, plus P_i - l+, P = (0, k+, p+),
D_i = 2 mu_i (P_i - l+) - t_i + i eta.  Damped l+ value [LF.27a] = 2 pi i * residues in the upper half plane (mu_i > 0).
Numerator gamma^rho (p-l)slash gamma^mu (k-l)slash gamma_rho.  Transliterated by hand from the definitions, one chain, not the Lean evaluator.
(1) (i), (ii), (iv): target factor = random atoms on the support |k+| < P+ = 1 (no regularity at all), tt above threshold
(2) c^mu = int dl- A(l-), A = tt^-1 coefficient of the phi average at sigma = 0; covariant value i pi gamma^mu, at every sign order of (0, k-, p-)
(3) int dl- |A| as k- -> 0 (absolute integrability in the outer point, N1e)
"""
import numpy as np
rng = np.random.default_rng(5)
s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1])
def kr(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
E = [kr(sx, s0, s0), kr(sy, s0, s0), kr(sz, sx, s0), kr(sz, sy, s0), kr(sz, sz, sx), kr(sz, sz, sy)]
g = [E[0]] + [1j*e for e in E[1:]]; met = [1., -1, -1, -1, -1, -1]     # 3 = z, 1, 2 = perp, 4 = extra direction
gp, gm = (g[0]+g[3])/2**.5, (g[0]-g[3])/2**.5
MU = [gp, gm, g[1], g[2]]; B = [gm, gp, -g[1], -g[2], -g[4]]; q = np.array([-.4, 1.7])
def tens(dim):   # numerator tensor [a, mu, b, :, :]; dim = 4 or 6 values of rho
    con = lambda M: sum(met[r]*g[r] @ M @ g[r] for r in range(dim))
    return np.array([[[con(a @ m @ b) for b in B] for m in MU] for a in B]).transpose(0, 1, 3, 4, 2)   # [a, mu, i, j, b]
C4, C6 = tens(4), tens(6); Gam = rng.normal(size=(8, 8)); C6s = np.einsum('amijb,ji->amb', C6, Gam).sum(1)


def kernel(C, km, kp, kT, lm, tt, sig, eta, nphi=32):
    """phi average of the l+ value, for an array kp of k+; C = [a, ..., b]-tensor"""
    phi = 2*np.pi*(np.arange(nphi)+.5)/nphi; u = (tt*(1-sig))**.5
    v = np.stack([u*np.cos(phi), u*np.sin(phi)]); kp = np.atleast_1d(kp)[:, None]
    mu = np.array([0, km, km+q[1]]) - lm; P = [0*kp, kp, kp+q[0]]
    t0 = tt + 0*phi[None] - 1j*eta; t1 = tt - 2*(kT @ v)[None] + kT@kT - 1j*eta; t = [t0, t1, t1]
    pos = [i for i in range(3) if mu[i] > 0]; neg = [i for i in range(3) if mu[i] < 0]
    sh = np.broadcast_shapes(kp.shape, t1.shape); xT = np.broadcast_to((kT[:, None]-v)[:, None], (2,)+sh)
    lead = -2j*np.pi/(8*mu.prod())*C[0, ..., 0]
    if not pos: return np.zeros((len(kp),)+lead.shape, complex)
    if not neg: return np.broadcast_to(lead, (len(kp),)+lead.shape)
    r, sg, arc = (pos[0], 1, 0*lead) if len(pos) == 1 else (neg[0], -1, lead)
    lp = P[r] - t[r]/(2*mu[r]); D = 1
    for j in range(3):
        if j != r: D = D*(2*mu[j]*(P[j]-lp) - t[j])
    ln = lambda i: np.array([np.broadcast_to(P[i]-lp, sh), np.full(sh, mu[i]), xT[0], xT[1]])
    ex = sig*tt
    val = np.einsum('aki,a...b,bki->k...', ln(2)*(sg*2j*np.pi/(-2*mu[r])/D), C[:4, ..., :4], ln(1))/nphi
    val = val + np.multiply.outer((sg*2j*np.pi/(-2*mu[r])/D).mean(1), C[4, ..., 4]*ex)
    return val + arc


if __name__ == "__main__":
    kT = np.array([.5, -.2]); kp = rng.uniform(-1, 1, 200); w = rng.normal(size=200)
    sg = [1e-6, 1e-4, 1e-2, .1, .5, .9, 1.]; big = np.array([1e4, 2e4, 4e4, 8e4]); V = np.vander(1/big, 4, increasing=True)
    print("(1)   k-     p-     l-   |  max_s |G_eta - G_{eta/10}|, eta = 1e-2, 1e-4  | max_s |dG|/s, tt=20,100 | max_s tt^2|dR|/s, tt=20,100,1e3 | tt^2|R(0)|")
    for km in (.8, -.6, -2.5):
        s = sorted([0, km, km+q[1]])
        for lm in (s[0]+.4*(s[1]-s[0]), s[1]+.4*(s[2]-s[1])):
            G = lambda tt, sig, eta: w @ kernel(C6s, km, kp, kT, lm, tt, sig, eta)
            ci = [max(abs(G(20., x, e)-G(20., x, e/10)) for x in sg+[0.]) for e in (1e-2, 1e-4)]
            c2 = [max(abs(G(tt, x, e)-G(tt, 0., e))/x for x in sg for e in (1e-1, 1e-4, 1e-8)) for tt in (20., 100.)]
            fit = {x: np.linalg.solve(V, [G(b, x, 0.) for b in big]) for x in sg+[0.]}
            R = {(tt, x): G(tt, x, 0.)-fit[x][0]-fit[x][1]/tt for tt in (20., 100., 1e3) for x in sg+[0.]}
            c4 = [max(tt**2*abs(R[tt, x]-R[tt, 0.])/x for x in sg[2:]) for tt in (20., 100., 1e3)]
            print(f"   {km:6.2f} {km+q[1]:6.2f} {lm:6.2f} | ", " ".join(f"{c:9.2e}" for c in ci), " | ", " ".join(f"{c:9.3g}" for c in c2),
                  " | ", " ".join(f"{c:9.3g}" for c in c4), f" | {1e6*abs(R[1e3, 0.]):9.3g}")

    x, wg = np.polynomial.legendre.leggauss(24)
    def Acoef(km, kp, kT, lm):
        m = np.array([0, km, km+q[1]])-lm; sc = max(1., (kT@kT+abs(kp*km)+1)*max(abs(m))/min(abs(m)))
        T = 200*sc*np.array([1., 2, 4, 8, 16]); F = np.array([kernel(C4, km, kp, kT, lm, t, 0., 0.)[0] for t in T])
        return np.linalg.solve(np.vander(1/T, 5, increasing=True), F.reshape(5, -1))[1].reshape(F.shape[1:])
    def cmat(km, kp, kT, absval=False):
        s = sorted([0, km, km+q[1]]); out = 0
        for a, b in zip(s, s[1:]):
            for z, h in zip(x, wg):
                A = Acoef(km, kp, kT, (a+b)/2+(b-a)/2*z); out = out + h*(b-a)/2*(abs(A).max(axis=(1, 2)) if absval else A)
        return out
    print("(2) c^mu against i pi gamma^mu, mu = +, -, 1, 2: largest deviation relative to pi")
    for km in (.8, .05, -.6, -1.65, -2.5):
        for kpv, kt in ((.3, kT), (-.7, 2*kT)):
            c = cmat(km, kpv, kt); print(f"   k-={km:5.2f} p-={km+q[1]:5.2f} k+={kpv:5.2f} kT^2={kt@kt:.2f}  ", " ".join(f"{abs(c[i]-1j*np.pi*MU[i]).max()/np.pi:8.1e}" for i in range(4)))
    print("(3) int dl- max|A^mu| as k- -> 0 (k+ = 0.3)")
    for km in (.1, .01, .001, .0001): print(f"   k-={km:7.4f} ", " ".join(f"{v:9.3g}" for v in cmat(km, .3, kT, True)))
