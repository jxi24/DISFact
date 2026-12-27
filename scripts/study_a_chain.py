#!/usr/bin/env python3
"""P4.h11.c3, P4.h12: DIS region terms (hard part of order 0) against their PDF partners, from the definitions.  numpy.
Run: python3 -I scripts/study_a_chain.py          (NOTES/study-p4k2-matching.md)
Copies, for one quark chain T -> ... -> T (quark target): quarkLineD [GE.E22], vertexLineD [GE.E24c], gluonTermsD [GE.E23a],
tgtGluonKEntry [GE.E24m], pairPieceLines/pairNestAmpD [GE.E24z2,z4], photonSplit [GE.E23b], eikVertexD, eikLinesD,
pdfLineD [GE.E32b,d,e], cut factors [LF.10], [GE.E29k].  The d-dimensional reduction flatMatD is done with a true Clifford
algebra in D = 4, 6 dimensions: gamma^mu x 1 and i gamma5 x sigma, partial trace over the second factor; the regulated
transverse momentum rho sits in dimension 5 and is averaged over its sign.
It is a hand copy, not a run of Lean.  Colour: both sides carry the same matrix T^a T^a (see the notes), dropped.
"""
import itertools, math
import numpy as np
rng = np.random.default_rng(5)
s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]]); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1])
g4 = [np.kron(sz, s0).astype(complex)] + [np.kron(1j * sy, s) for s in (sx, sy, sz)]
g5 = 1j * g4[0] @ g4[1] @ g4[2] @ g4[3]
GS = 4 * math.pi

class Alg:
    def __init__(s, D):
        s.D = D
        if D == 4: G = g4
        else: G = [np.kron(g, s0) for g in g4] + [np.kron(1j * g5, sx), np.kron(1j * g5, sy)]
        s.n = len(G[0]); s.one = np.eye(s.n, dtype=complex)
        # light-front basis: v = (v+, v-, v1, v2, rho); p = v+ gamma^- + v- gamma^+ - v_T gamma_T
        s.gp = (G[0] + G[3]) / math.sqrt(2); s.gm = (G[0] - G[3]) / math.sqrt(2); s.perp = [G[1], G[2]] + G[4:]
        s.pairs = [(s.gp, s.gm, 1), (s.gm, s.gp, 1)] + [(x, x, -1) for x in s.perp]      # gamma^mu .. gamma_mu
    def sl(s, v):
        r = v[0] * s.gm + v[1] * s.gp - v[2] * s.perp[0] - v[3] * s.perp[1]
        return r - v[4] * s.perp[2] if s.D > 4 else r
    def red(s, M):                                                             # partial trace: the 4 x 4 target matrix
        return M if s.D == 4 else np.einsum('iaja->ij', M.reshape(4, 2, 4, 2)) / 2

def vec(*a): return np.array(a, float)
def sq(v): return 2 * v[0] * v[1] - v[2] ** 2 - v[3] ** 2 - v[4] ** 2
def hat(v): return vec(v[0], 0, 0, 0, 0)                                       # GE.CompScale.collinear on every loop of p, l
def conj(left, c): return c if left else np.conj(c)
def prop(A, v, left, eta): return conj(left, 1j) / (sq(v) + (1 if left else -1) * 1j * eta) * A.sl(v)

def dis(A, chain, cuts, kin, eta, glu, inner_cut, nested=False, l_exact=True):
    """chain: list of ('T'|vertex, ...) factors in flow order given as callables-free data:
    ('line', v, left, cut) | ('g', end, left) | ('ph',).  cuts = (a, b): positions in `chain` of the two projected lines.
    glu: list of (coefficient, {vertex name: matrix or 'mu'}).  Returns the 4 x 4 outer matrix times all scalar factors."""
    P, q, Q, x = kin; d = A.D; out = 0
    Pq = P[0] * q[1]; Pt2 = Pq ** 2 / Q ** 2
    res = {}
    for F, ab in (('F1', (1 / (d - 2), 1 / ((d - 2) * Pt2))), ('F2', (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ** 2)))):
        tot = 0
        for mode, w in (('metric', -ab[0]), ('momenta', ab[1])):
            ph = [(x_, y_, e) for x_, y_, e in A.pairs] if mode == 'metric' else [(A.sl(P), A.sl(P), 1)]
            for (X, Y, e), (c, ends) in itertools.product(ph, glu):
                mus = A.pairs if any(isinstance(z, str) for z in ends.values()) else [(None, None, 1)]
                for M1, M2, e2 in mus:
                    facs = []; seen = [X, Y]; mu = [M1, M2]
                    for f in chain:
                        if f[0] == 'line':
                            facs.append(A.one if f[1] is None else A.sl(f[1]) if f[3] else prop(A, f[1], f[2], eta))
                        elif f[0] == 'ph': facs.append(conj(f[1], 1j) * seen.pop(0))
                        else:
                            z = ends[f[1]]; facs.append(conj(f[2], 1j * GS) * (mu.pop(0) if isinstance(z, str) else z))
                    a, b = cuts                                               # projected lines sit in the outer piece
                    mul = lambda fs: np.linalg.multi_dot([A.one, A.one] + fs[::-1])
                    hard = mul(facs[a + 1:b]); outer = mul(facs[b:]) @ (A.gp / 2) @ mul(facs[:a + 1])
                    tr = np.trace(hard @ A.gm / 2) * 4 / A.n
                    tot += w * c * e * e2 * tr * A.red(outer)
        res[F] = tot / (4 * math.pi)
    return res

def pdf(A, chain, junction, glu, eta):
    """chain factors as in dis(); the operator vertex gamma^+/2 (s = 1) sits after position `junction`."""
    out = 0
    for c, ends in glu:
        for M1, M2, e2 in (A.pairs if any(isinstance(z, str) for z in ends.values()) else [(None, None, 1)]):
            mu = [M1, M2]; M = A.one
            for i, f in enumerate(chain):
                if f[0] == 'line': F = A.one if f[1] is None else A.sl(f[1]) if f[3] else prop(A, f[1], f[2], eta)
                else: z = ends[f[1]]; F = conj(f[2], 1j * GS) * (mu.pop(0) if isinstance(z, str) else z)
                M = F @ M
                if i == junction: M = A.gp / 2 @ M
            out = out + c * e2 * A.red(M)
    return out
def eik(left, pplus, eta): return conj(left, 1j) / (pplus + (1 if left else -1) * 1j * eta)        # eikonalProp
def eikv(left): return conj(left, 1j * GS)                                      # eikVertexD, n on the other end: gamma^+

XP, Q, PP = 0.3, 7.0, 1.0
P = vec(PP, 0, 0, 0, 0); q = vec(-XP * PP, Q * Q / (2 * XP * PP), 0, 0, 0); KIN = (P, q, Q, XP)
qm = q[1]; CUTQ = vec(0, qm, 0, 0, 0)                                           # hard cut quark (0, q^-, 0)
BORN = {'F1': 0.5, 'F2': XP}                                                    # i.weight x (1/2 or 1)
def avg(A, f, l, *a):                                                           # average over the sign of rho
    if A.D == 4: return f(A, l, *a)
    m = l.copy(); m[4] *= -1
    r, s = f(A, l, *a), f(A, m, *a)
    return {k: (r[k] + s[k]) / 2 for k in r} if isinstance(r, dict) else (r + s) / 2
def onshell(lp, a, b, rho): return vec(lp, (a * a + b * b + rho * rho) / (2 * lp), a, b, rho)
def ln(v, left=True, cut=False): return ('line', v, left, cut)
T0 = ln(None)
CUTQF = math.pi / qm                                                            # pi theta/q^-
def cutg(l): return math.pi / l[0]

# ---- region terms.  quark flow T -> left vertices -> cut -> right vertices -> T
def lad_top(A, l, p, eta):                                                      # ladder, T_{T,x,y}
    k = p - l
    ch = [T0, ('g', 'x', True), ln(k), ('ph', True), ln(CUTQ, cut=True), ('ph', False), ln(k, False), ('g', 'y', False), T0]
    return dis(A, ch, (2, 6), KIN, eta, [(-1, dict(x='mu', y='mu'))], False)
def lad_pdf(A, l, p, eta):
    k = p - l
    return pdf(A, [T0, ('g', 'x', True), ln(k), ln(k, False), ('g', 'y', False), T0], 2, [(-1, dict(x='mu', y='mu'))], eta)
def kend(A, l, exact): return A.sl(l if exact else hat(l))
def lad_x(A, l, p, eta, exact=True, nested=False):                              # ladder, T_{T,x} (nested: T_{T,x} T_{T,x,y})
    k = p - l                                                                    # K gluon: x end gamma^+, y end l-slash
    ch = [T0, ('g', 'x', True), ln(k), ('ph', True), ln(CUTQ, cut=True), ('ph', False), ln(hat(k), False), ('g', 'y', False), T0]
    return dis(A, ch, (2, 6) if nested else (2, 8), KIN, eta, [(-1 / l[0], dict(x=A.gp, y=kend(A, l, exact)))], True)
def int_x(A, l, p, eta, exact=True):                                            # real interference, T_{T,x}: x c | y c'
    k = p - l; R = CUTQ + hat(l)
    ch = [T0, ('g', 'x', True), ln(k), ('ph', True), ln(CUTQ, cut=True), ('g', 'y', False), ln(R, False), ('ph', False), T0]
    return dis(A, ch, (2, 8), KIN, eta, [(-1 / l[0], dict(x=A.gp, y=kend(A, l, exact)))], True)
def real_pdf(A, l, p, eta):                                                     # x left, eikonalG right, gluon cut
    k = p - l
    return pdf(A, [T0, ('g', 'x', True), ln(k), T0], 2, [(-1, dict(x=A.gp))], eta) * eikv(False)
def ver_x(A, l, p, eta, exact=True):                                            # vertex, T_{T,x}: x c y | c'; l uncut, leaves x
    k = p - l; S = CUTQ - hat(l); s = -1j / (sq(l) + 1j * eta)
    ch = [T0, ('g', 'x', True), ln(k), ('ph', True), ln(S), ('g', 'y', True), ln(CUTQ, cut=True), ('ph', False), T0]
    return dis(A, ch, (2, 8), KIN, eta, [(s / l[0], dict(x=A.gp, y=kend(A, l, exact)))], True)
def ver_pdf(A, l, p, eta):                                                      # x left, eikonalG left
    k = p - l
    return pdf(A, [T0, ('g', 'x', True), ln(k), T0], 2, [(-1j / (sq(l) + 1j * eta), dict(x=A.gp))], eta) * eikv(True)
# two target K gluons g1, g2 into the hard part; the target slot n_mu is common to both sides (tgtGluonKEntry, eikVertexD)
def two(A, order, g1, g2, eta):
    """order: 'LL' (c, y1, y2 | c'), 'RR' mirrored, 'LR' (c, y1 | y2, c')"""
    e = dict(y1=A.sl(hat(g1)) / g1[0], y2=A.sl(hat(g2)) / g2[0]); G1, G2 = hat(g1), hat(g2)
    if order == 'LL': ch = [T0, ('ph', True), ln(CUTQ - G1 - G2), ('g', 'y1', True), ln(CUTQ - G2), ('g', 'y2', True), ln(CUTQ, cut=True), ('ph', False), T0]
    if order == 'LR': ch = [T0, ('ph', True), ln(CUTQ - G1), ('g', 'y1', True), ln(CUTQ, cut=True), ('g', 'y2', False), ln(CUTQ - G2, False), ('ph', False), T0]
    return dis(A, ch, (0, 8), KIN, eta, [(1, e)], True)
def two_pdf(A, order, g1, g2, eta):
    J = A.red(A.gp / 2)
    if order == 'LL': return J * eikv(True) ** 2 * eik(True, -(g1 + g2)[0], eta) * eik(True, -g2[0], eta)
    # right of the cut a gluon g2 leaves T on the right: momentum into T, so the segment carries -g2^+
    return J * eikv(True) * eik(True, -g1[0], eta) * eikv(False) * eik(False, -g2[0], eta)

def ratio(M, N):                                                                # best constant and residual
    c = np.vdot(N, M) / np.vdot(N, N); return c, np.abs(M - c * N).max() / np.abs(M).max()
def point(D, virtual=False):
    r = rng.uniform
    p = vec(XP * PP if virtual else r(.35, .95), -r(.1, 2), r(-.7, .7), r(-.7, .7), 0)
    rho = r(-1.5, 1.5) if D > 4 else 0
    if virtual: return p, vec(r(-.4, .6), r(-3, 3), r(-1, 1), r(-1, 1), rho)
    return p, onshell(p[0] - XP * PP, r(-1, 1), r(-1, 1), rho)

def main():
    print('A. absolute ratio DIS/PDF including pi/q^-, 1/(4 pi), photon weights; expected F1 0.5, F2 x = %.1f' % XP)
    for name, dfun, pfun, virt, eikf in (
            ('ladder {T,x,y}', lad_top, lad_pdf, False, None),
            ('interference {T,x}', int_x, real_pdf, False, lambda l, e: eik(False, l[0], e)),
            ('vertex {T,x}', ver_x, ver_pdf, True, lambda l, e: eik(True, -l[0], e))):
        for D in (4, 6):
            A = Alg(D); worst = {}
            for eta in (.3, 1e-3):
                for _ in range(20):
                    p, l = point(D, virt)
                    d = avg(A, dfun, l, p, eta); n = avg(A, pfun, l, p, eta)
                    if eikf: n = n * eikf(l, eta / (2 * qm))                    # PDF at eikonal eta/(2 q^-)
                    for F in d:
                        c, res = ratio(CUTQF * d[F], BORN[F] * n); worst[F] = max(worst.get(F, 0), abs(c - 1), res)
            print('  %-20s D=%d  max |ratio - 1|, 40 points, eta .3 and 1e-3:  F1 %.1e  F2 %.1e' % (name, D, worst['F1'], worst['F2']))
    A = Alg(4)
    for order in ('LL', 'LR'):
        w = 0; bad = 0
        for eta in (.3, 1e-3):
            for _ in range(20):
                g1, g2 = (vec(rng.uniform(-.4, .5), *rng.uniform(-1, 1, 3), 0) for _ in range(2))
                d = two(A, order, g1, g2, eta); n = two_pdf(A, order, g1, g2, eta / (2 * qm)); m = two_pdf(A, order, g1, g2, -eta / (2 * qm))
                for F in d:
                    c, r = ratio(CUTQF * d[F], BORN[F] * n); w = max(w, abs(c - 1), r); bad = max(bad, abs(ratio(CUTQF * d[F], BORN[F] * m)[0] - 1))
        print('  two target K gluons %s: max |ratio - 1| %.1e   (control, eikonal eta reversed: %.1e)' % (order, w, bad))
    A = Alg(6); p, l = point(6)
    c = ratio(CUTQF * avg(A, lad_top, l, p, .3)['F1'], .5 * avg(Alg(4), lad_pdf, l * vec(1, 1, 1, 1, 0), p, .3))[0]
    print('  control: ladder D=6 against D=4 PDF chain, ratio %.3f (must differ from 1)' % abs(c))
    print('B. ladder {T,x}: K gluon l at y next to the right target leg; hard line (p-l)^ has square 0, so 1/(-i eta)')
    for D in (4, 6):
        A = Alg(D); p, l = point(D)
        for exact in (True, False):
            for nested in (False, True):
                v = [np.abs(avg(A, lad_x, l, p, e, exact, nested)['F1']).max() for e in (1e-1, 1e-3, 1e-5)]
                print('  D=%d  K slash %s  %-22s |value| at eta 1e-1, 1e-3, 1e-5: %s' % (D, 'exact l (Lean)' if exact else 'projected l  ', 'T_{T,x}T_{T,x,y}' if nested else 'T_{T,x}', '  '.join('%.3e' % z for z in v)))
    A = Alg(4); p, l = point(4); e = 1e-5
    D1 = avg(A, lad_x, l, p, e)['F1'] - avg(A, lad_x, l, p, e, True, True)['F1']
    print('  C_{T,x} = T_{T,x} - T_{T,x}T_{T,x,y} at eta 1e-5: max entry %.3e; predicted part along l_T-slash gamma^- gamma^+: residual %.1e'
          % (np.abs(D1).max(), ratio(D1, A.red(A.sl(l * vec(0, 0, 1, 1, 0)) @ A.gm @ A.gp))[1]))
    print('C. projected K slash instead of the exact one: the other classes do not change')
    for name, f, virt in (('interference', int_x, False), ('vertex', ver_x, True)):
        A = Alg(6); w = 0
        for _ in range(20):
            p, l = point(6, virt); a, b = avg(A, f, l, p, .1), avg(A, f, l, p, .1, False)
            w = max(w, *(np.abs(a[F] - b[F]).max() / np.abs(b[F]).max() for F in a))
        print('  %-13s max relative change %.1e' % (name, w))

if __name__ == '__main__': main()
