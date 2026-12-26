#!/usr/bin/env python3
"""[P5.V] / [R.15c.4], struck line, exact graph and T_{T}: does the UV-subtracted dim-reg value tend to the 4-d integral?
Run: OMP_NUM_THREADS=1 python3 -I scripts/study_c_struck_dimreg.py   (numpy, a few seconds)
Fixed (k^-, k_T), -g part of the photon tensor, amplitude 1 on 0 < k^+ <= 1.  y = l^-/P^-, d = l_T - y P_T, P^2 = d^2/(y(1-y)),
D^2 = y(1-y) Pm, Pm = largest P^2 in the support.  Per unit c = 16 pi^2 / P^-:
 real:  c y (1-eps) theta(|d| < D)/d^2 in 2-2eps dimensions;  virtual: scaleless, value 0;  uvSub: A0 = -c y, C = +c y [G.35s.d8].
 4-d (left): real + virtual + c y/(l_T^2+mu^2) + pi C b, taken from study_c_k2_remainder.py (which leaves out pi C b, added here).
Part 2: the tail identity that turns the dim-reg value of T_{T,x..} (real cut) into an absolutely convergent integral at Re eps < 0."""
import importlib.util, math, os
import numpy as np
d = os.path.dirname(os.path.abspath(__file__)); s = importlib.util.spec_from_file_location("S", os.path.join(d, "study_c_k2_remainder.py")); S = importlib.util.module_from_spec(s); s.loader.exec_module(S)
gx, gw = np.polynomial.legendre.leggauss(24); gx = (gx + 1) / 2; gw = gw / 2; X = S.XB
YY = gx ** 3 * (10 - 15 * gx + 6 * gx ** 2); YW = gw * 30 * gx ** 2 * (1 - gx) ** 2          # y nodes, graded at both ends
S.AMP = lambda kp, km, kx, ky: np.where((kp > 0) & (kp <= 1), 1.0, 0.0)
def four(t, Q2, km, kT, na=48, comp=True, vir=True):
    q = Q2 / (2 * X); P = q if t == "0" else q + km; pT = (0., 0.) if t == "0" else kT
    kon = X + (pT[0] ** 2 + pT[1] ** 2) / (2 * P); Pm = 2 * P * (1 - kon)
    tot = 0.0; th = (np.arange(na) + .5) * 2 * math.pi / na
    for y, wy in zip(YY, YW):
        D = math.sqrt(y * (1 - y) * Pm); ed = np.concatenate([D * 10.0 ** np.arange(-5, 0.5, .5), D * 10.0 ** np.arange(.5, 5.1, .5)])
        for a, b in zip(ed, ed[1:]):
            r = a + (b - a) * gx[:, None]; w = gw[:, None] * (b - a) * r * 2 * math.pi / na
            lx = y * pT[0] + r * np.cos(th); ly = y * pT[1] + r * np.sin(th); o = np.ones_like(lx)
            x = [np.asarray(v * o, S.LD) for v in (km, kT[0], kT[1], y * P)] + [np.asarray(lx, S.LD), np.asarray(ly, S.LD)]
            f = S.real("struck", t, "g", q, *x) + (S.virt_sub("struck", t, "g", q, *x) if vir else 0)
            tot += wy * P * float((w * f).sum())
        if comp: tot += wy * P * math.pi * 16 * math.pi ** 2 * y / P
    return tot, P, Pm
def dimreg(eps, P, Pm, mu2=S.MU2):
    om = math.pi ** (1 - eps) / math.gamma(1 - eps); y = YY
    real = (1 - eps) * om * (y * (y * (1 - y) * Pm) ** (-eps)).dot(YW) / (-eps)
    uv = -.5 * (1 - eps) * math.pi ** (1 - eps) * math.gamma(eps) * mu2 ** (-eps)      # (A0 + eps C)/(t + mu^2)
    bump = .5 * math.pi * math.pi ** (-eps) * math.gamma(1 + eps) * mu2 ** (-eps)      # pi C x DR[b], b = (mu^2/pi)(t+mu^2)^-2
    return 16 * math.pi ** 2 * (real - uv + bump)
if __name__ == "__main__":
    print("1. UV-subtracted dim-reg value against the 4-d integral")
    for t, Q2, km, kT in (("G", 10., -.7, (.4, .3)), ("0", 10., -.7, (.4, .3)), ("G", 300., -1.2, (.9, -.5)), ("0", 300., -1.2, (.9, -.5))):
        v, P, Pm = four(t, Q2, km, kT); v2, _, _ = four(t, Q2, km, kT, na=24); nc, _, _ = four(t, Q2, km, kT, comp=False)
        exact = 16 * math.pi ** 3 * .5 * (math.log(Pm / S.MU2) - 1)
        print(f"  {t} Q2 {Q2}: 4-d {v:.5f} (24 angles {v2:.5f}), closed form {exact:.5f}; dim reg eps = -1e-2..1e-2: " + " ".join(f"{dimreg(e, P, Pm):.4f}" for e in (-1e-2, -1e-4, 1e-4, 1e-2)) + f"; control without C: {nc:.3f}")
    print("2. DR[t/(t+M)^2] (tail 1/t) = int t^-eps (t/(t+M)^2 - 1/t) dt at -1 < eps < 0, M = 0.7")
    for e in (-.3, -.6):
        u = np.linspace(-60, 60, 240001); t = np.exp(u); M = .7
        num = (t ** (1 - e) * (-(2 * M * t + M * M) / (t * (t + M) ** 2))).sum() * (u[1] - u[0]); ex = M ** (-e) * math.gamma(2 - e) * math.gamma(e)
        print(f"  eps {e}: integral {num:.8f}, continued value {ex:.8f}")
