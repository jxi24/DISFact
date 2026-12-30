#!/usr/bin/env python3
"""Power of the k = 2 four-quark tree graph with an exchanged gluon (gluon cut), NOTES/generic-class-graph-list.md (#387).
Legs a -> photon -> b on the left, c -> photon -> d on the right; l = q + a - b is the cut gluon.  Model: P+ = m = 1, x = 0.3,
T = prod |k+|^(e-1) (1-|k+|)^2 exp(-|k^2|-kT^2) x fixed spin tensor (gamma^- on both spinor pairs), support K = a - b spacelike.
Uncut quark lines 1/(K^2 + i w), w = 1 or 0.25: a cutoff for power counting, NOT the graph's i0.  Value relative to Born up to a constant.
Weights: none = what H3 decay gives; K = extra factor (1+|K^2|+K_T^2)^-3.  Usage: python3 scripts/generic_class_softquark.py [samples]"""
import sys
import numpy as np
x = 0.3


def run(Q, e, w, n, seed):
    r = np.random.default_rng(seed); qm = Q * Q / (2 * x); lo = np.log(1e-3 / Q**2)
    W = np.ones(n)
    aT, bT, cT = (r.normal(size=(n, 2)) * .8 for _ in range(3))
    for v in (aT, bT, cT): W *= 2 * np.pi * .64 * np.exp((v**2).sum(1) / 1.28)
    sq = lambda v: (v**2).sum(1)

    def lap(s): u = r.laplace(size=n) * s; return u, 2 * s * np.exp(abs(u) / s)
    am, j = lap(2.); W *= j
    dm, j = lap(2.); W *= j
    def soft(kT):                                     # k+ log-uniform with sign, k^2 Laplace -> k-
        L = r.uniform(lo, 0, n); p = np.exp(L) * r.choice([-1, 1], n); v, j = lap(1.)
        return p, (v + sq(kT)) / (2 * p), v, j * (-lo) * 2 / 2          # dk+ dk- = |k+| dL * dk^2/(2|k+|)
    bp, bm, b2, j = soft(bT); W *= j
    cp, _, _, _ = soft(cT); W *= abs(cp) * (-lo) * 2
    lm = qm + am - bm; ok = lm > 1e-9 * qm; lm = np.where(ok, lm, 1.)
    lT = aT - bT; ap = x + bp + sq(lT) / (2 * lm); W /= 2 * lm            # delta(l^2)
    Kp, Km, KT = ap - bp, am - bm, lT                                     # total momentum on the left
    dp, dT = Kp + cp, KT + cT; cm = dm - Km
    K2 = 2 * Kp * Km - sq(KT)
    ok &= (Kp < 1) & (K2 <= 0) & (abs(ap) < 1) & (abs(dp) < 1)
    T = np.ones(n)
    for p, m, t in ((ap, am, aT), (bp, bm, bT), (cp, cm, cT), (dp, dm, dT)):
        T *= np.where(ok, abs(p), 1.)**(e - 1) * (1 - np.minimum(abs(p), 1))**2 * np.exp(-np.minimum(abs(2 * p * m - sq(t)) + sq(t), 700))
    s = 2 * (ap - x) * (qm + am) - sq(aT); s2 = 2 * (dp - x) * (qm + dm) - sq(dT)
    f = np.where(ok, 32 * (qm + am) * (qm + dm) * np.real(1 / ((s + 1j * w) * (s2 - 1j * w))) * T * W, 0.)
    g = f * (1 + abs(K2) + sq(KT))**-3.
    return [(v.mean(), v.std() / n**.5) for v in (f, g)]


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4_000_000
    Qs = (8, 16, 32, 64, 128)
    for e in (1., .75, .55):
        for w in ((1., .25) if e == 1 else (1.,)):
            R = [run(Q, e, w, n, 1) for Q in Qs]
            for i, nm in enumerate(('none', 'K')):
                v = [z[i] for z in R]
                pw = [-np.log2(abs(v[j + 1][0] / v[j][0])) for j in range(len(Qs) - 1)]
                print('e=%.2f w=%.2f weight=%-4s ' % (e, w, nm), ' '.join('%.3g(%.0e)' % z for z in v), ' powers', ' '.join('%.2f' % p for p in pw),
                      ' expected %s' % ('%.1f' % (4 * e - 4) if i == 0 else 'falls'))
