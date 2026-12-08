#!/usr/bin/env python3
"""Phase-T check of the option (iii) vertex constant (Agent M, 2026-12-03).

Question (#13 decision 3): for a real target (general k_T, K+ != 0), is the l+-integrated UV
coefficient of the light-front current vertex proportional to gamma^mu as a matrix, including its
O(eps) part, once sandwiched with the on-shell final quark (u-bar(K) on the left)?  If so, a
single scalar tuned mass mu_V works in the real-target disIntegrand.

Method (exact rational arithmetic, pure Python):
* Feynman gauge, massless; vertex numerator gamma^a X gamma^mu Y gamma_a with X = (K-l)-slash,
  Y = (k-l)-slash, using the d-dimensional identity  -2 Y gamma^mu X + (4-d) X gamma^mu Y.
* Light-front split of each quark line, p-slash = p_on-slash + gamma+ D/(2p+); all four terms
  on x on, on x inst, inst x on, inst x inst are kept (B40 full numerator, 2026-12-07; the
  inst x inst term has one denominator and is constant in l_T, so it drops out of the u^2 term).
  The l- integrals are done by residues (region 0 < l+ < K+: lone gluon pole; K+ < l+ < k+:
  lone (k-l) pole).
* l_T = lambda w, |w| = 1 in n = d-2 transverse dimensions; Laurent expansion in u = 1/lambda,
  coefficient of u^2 (the log-divergent term); angular average over w in n dimensions
  (pairings, weight 1/(n(n+2)...)); transverse contractions sum_i gamma^i R gamma^i in n dims.
* Clifford algebra on gamma+, gamma-, gamma^e (along k_T), gamma^p (a second transverse
  direction); the open index mu in {+,-,e,p}.
* Test: K-slash . A(mu) = c . K-slash . gamma^mu for a scalar c, where A(mu) is the
  l+-integrated coefficient (Gauss-Legendre in floats; endpoint/interior behaviour checked).
Run: python3 -I scripts/phaseT_vertex.py
"""
from fractions import Fraction as Fr
import itertools, math

# ---------------- polynomials in s (= w.e) and Laurent series in u ----------------
def padd(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
        if r[k] == 0: del r[k]
    return r
def pmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            r[a+b] = r.get(a+b, 0) + x*y
    return {k: v for k, v in r.items() if v != 0}
def pscale(p, c): return {k: v*c for k, v in p.items() if v*c != 0}
def pconst(c): return {0: Fr(c)} if c != 0 else {}

ORDER = 8  # keep u-powers up to this (relative) precision
class Ser:
    """Laurent series in u: dict power -> poly(s); truncated above `top`."""
    def __init__(self, d=None, top=None):
        self.d = {k: v for k, v in (d or {}).items() if v}; self.top = top
    @staticmethod
    def const(c, top): return Ser({0: pconst(c)}, top)
    def __add__(s, o):
        r = dict(s.d)
        for k, v in o.d.items(): r[k] = padd(r.get(k, {}), v)
        return Ser(r, min(s.top, o.top))
    def __neg__(s): return Ser({k: pscale(v, -1) for k, v in s.d.items()}, s.top)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        if not isinstance(o, Ser): return Ser({k: pscale(v, Fr(o)) for k, v in s.d.items()}, s.top)
        ls = min(s.d) if s.d else 0; lo = min(o.d) if o.d else 0
        top = min(s.top + lo, o.top + ls)
        r = {}
        for a, x in s.d.items():
            for b, y in o.d.items():
                if a + b <= top: r[a+b] = padd(r.get(a+b, {}), pmul(x, y))
        return Ser(r, top)
    def inv(s):
        m = min(s.d); c = s.d[m]
        assert list(c.keys()) == [0], "leading coefficient must be s-independent"
        c0 = c[0]
        # s = c0 u^m (1 + t), t = sum_{j>=1} t_j u^j
        prec = s.top - m
        t = {k - m: pscale(v, 1/c0) for k, v in s.d.items() if k != m}
        res = {0: pconst(1)}; term = {0: pconst(1)}
        for _ in range(prec):
            nt = {}
            for a, x in term.items():
                for b, y in t.items():
                    if a + b <= prec: nt[a+b] = padd(nt.get(a+b, {}), pscale(pmul(x, y), -1))
            term = nt
            for k, v in term.items(): res[k] = padd(res.get(k, {}), v)
        return Ser({k - m: pscale(v, 1/c0) for k, v in res.items()}, prec - m)

def lam(top):  # lambda = u^-1
    return Ser({-1: pconst(1)}, top)
def svar(top): return Ser({0: {1: Fr(1)}}, top)

# ---------------- Clifford algebra on (g+, g-, ge, gp) ----------------
# generators 0:+ 1:- 2:e 3:p ; eta: {g+,g-}=2, ge^2=-1, gp^2=-1
ETA = {(0,1): 1, (1,0): 1, (2,2): -1, (3,3): -1}
def eta(a, b): return ETA.get((a, b), 0)
def word_normal(w):
    """reduce a word (tuple of generator indices) to {sorted tuple: coeff}"""
    out = {}
    stack = [(tuple(w), Fr(1))]
    while stack:
        wd, c = stack.pop()
        for i in range(len(wd) - 1):
            a, b = wd[i], wd[i+1]
            if a == b:
                e = eta(a, a)
                if e != 0: stack.append((wd[:i] + wd[i+2:], c * e))
                break
            if a > b:
                stack.append((wd[:i] + (b, a) + wd[i+2:], -c))
                e = 2 * eta(a, b)
                if e != 0: stack.append((wd[:i] + wd[i+2:], c * e))
                break
        else:
            out[wd] = out.get(wd, 0) + c
    return {k: v for k, v in out.items() if v != 0}
def mat_mul(A, B):
    r = {}
    for wa, ca in A.items():
        for wb, cb in B.items():
            for w, c in word_normal(wa + wb).items():
                r[w] = r.get(w, 0) + ca*cb*c
    return {k: v for k, v in r.items() if v != 0}
def slash_vec(plus, minus, te, tp):
    """slash of vector (v+, v-, v_T = te e + tp p): v+ g- + v- g+ - (te ge + tp gp)"""
    m = {}
    if plus: m[(1,)] = Fr(plus)
    if minus: m[(0,)] = Fr(minus)
    if te: m[(2,)] = -Fr(te)
    if tp: m[(3,)] = -Fr(tp)
    return m

# words: tuple of letters; letter = ('c', (plus,minus,te,tp)) concrete vector, or ('W',) for
# slash(w), or ('F', label) formal transverse unit vector (after pairing)
def contract_C(R, n):
    """sum_i gamma^i R gamma^i over n transverse dims; R tuple of letters (concrete/formal);
    returns list of (coef, word)"""
    if not R: return [(Fr(-n), ())]
    x1, rest = R[0], R[1:]
    out = [(-c, (x1,) + w) for c, w in contract_C(rest, n)]
    # - 2 R' slash(x1_T)
    if x1[0] == 'c':
        p, m, te, tp = x1[1]
        if te or tp: out.append((Fr(-2), rest + (('c', (0, 0, te, tp)),)))
    elif x1[0] == 'F':
        out.append((Fr(-2), rest + (x1,)))
    return out
def contract_formal(word, n):
    """contract all formal pairs; returns list of (coef, word of concrete letters)"""
    labels = [l[1] for l in word if l[0] == 'F']
    if not labels: return [(Fr(1), word)]
    j = labels[0]
    i1 = next(i for i, l in enumerate(word) if l == ('F', j))
    i2 = next(i for i, l in enumerate(word) if l == ('F', j) and i > i1)
    A, B, C = word[:i1], word[i1+1:i2], word[i2+1:]
    res = []
    for c, w in contract_C(B, n):
        for c2, w2 in contract_formal(A + w + C, n):
            res.append((c * c2, w2))
    return res
def eval_word(word):
    M = {(): Fr(1)}
    for l in word:
        assert l[0] == 'c'
        M = mat_mul(M, slash_vec(*l[1]))
    return M

def perfect_matchings(idx):
    if not idx: yield []; return
    a = idx[0]
    for k in range(1, len(idx)):
        b = idx[k]
        for rest in perfect_matchings(idx[1:k] + idx[k+1:]):
            yield [(a, b)] + rest

def angular_average(spow, word, n, E):
    """average of s^spow * word (word has 'W' letters) over the unit sphere in n dims;
    s = w.e, e = transverse unit vector E=(te,tp)=(1,0). Returns matrix dict."""
    slots = [('S', None)] * spow + [('W', i) for i, l in enumerate(word) if l[0] == 'W']
    deg = len(slots)
    if deg % 2: return {}
    weight = Fr(1)
    for j in range(deg // 2): weight /= (n + 2 * j)
    total = {}
    for match in perfect_matchings(list(range(deg))):
        coef = Fr(1); w = list(word); lab = 0; ok = True
        for a, b in match:
            sa, sb = slots[a], slots[b]
            if sa[0] == 'S' and sb[0] == 'S': continue
            if sa[0] == 'S' or sb[0] == 'S':
                pos = (sb if sa[0] == 'S' else sa)[1]
                w[pos] = ('c', (0, 0, 1, 0))   # slash(e)
            else:
                w[sa[1]] = ('F', lab); w[sb[1]] = ('F', lab); lab += 1
        for c, wd in contract_formal(tuple(w), n):
            for k, v in eval_word(wd).items():
                total[k] = total.get(k, 0) + coef * c * v
    return {k: v * weight for k, v in total.items() if v != 0}

# ---------------- the vertex at one l+ ----------------
def gamma_mu(mu):  # contravariant gamma^mu as matrix dict
    return {'+': {(0,): Fr(1)}, '-': {(1,): Fr(1)}, 'e': {(2,): Fr(1)}, 'p': {(3,): Fr(1)}}[mu]

def uv_coefficient(lp, kin, d, mu):
    """matrix coefficient of lambda^-2 (angular averaged) of the light-front vertex at l+ = lp"""
    kp, km, kap, Kp = kin['kp'], kin['km'], kin['kap'], kin['Kp']
    Km = kap * kap / (2 * Kp)
    n = d - 2
    TOP = 3   # we need the u^2 coefficient
    L = lam(TOP + 8); S = svar(TOP + 8)
    def C(x): return Ser.const(x, TOP + 8)
    bp = kp - lp; ap = Kp - lp
    # |b_T|^2 = kap^2 - 2 kap lambda s + lambda^2 (same for a_T since K_T = k_T)
    bT2 = C(kap*kap) - L * S * (2*kap) + L * L
    # poles of each line in l-
    pg = L * L * Fr(1, 1) * (1 / (2 * lp))
    p1 = C(km) - bT2 * (1 / (2 * bp))
    p2 = C(Km) - bT2 * (1 / (2 * ap))
    cg, c1, c2 = 2 * lp, -2 * bp, -2 * ap
    def res(cj, pj, others):  # residue at pj of prod 1/(c_i (l- - p_i))
        r = C(Fr(1) / cj)
        for ci, pi in others:
            r = r * ((pj - pi) * ci).inv()
        return r
    region_I = lp < Kp
    # J3 = int dl- 1/(Dg D1 D2), with the 2 pi i stripped
    if region_I:
        J3 = -res(cg, pg, [(c1, p1), (c2, p2)])
        Jg2 = -res(cg, pg, [(c2, p2)])
    else:
        J3 = res(c1, p1, [(cg, pg), (c2, p2)])
        Jg2 = Ser({}, TOP + 8)   # both poles lower -> 0
    Jg1 = -res(cg, pg, [(c1, p1)])
    # inst x inst (B40 full numerator): one denominator, residue at the lone gluon pole in
    # region I, 0 in region II; constant in lambda, so it never reaches the u^2 coefficient
    Jg0 = -res(cg, pg, []) if region_I else Ser({}, TOP + 8)
    # numerator letters: on-shell slashes as linear combos [(Ser coef, letter)]
    bminus = bT2 * (1 / (2 * bp)); aminus = bT2 * (1 / (2 * ap))
    def onshell(plus, minus_ser):
        return [(C(plus), ('c', (1, 0, 0, 0))), (minus_ser, ('c', (0, 1, 0, 0))),
                (C(kap), ('c', (0, 0, 1, 0))), (-L, ('W',))]
    gplus = [(C(1), ('c', (0, 1, 0, 0)))]   # slash of vector with v- = 1 is gamma+
    gmu = [(C(1), ('G', mu))]
    def V(X, Y):   # -2 Y g^mu X + (4-d) X g^mu Y as list of (coef, word)
        out = []
        for (cy, ly), (cx, lx) in itertools.product(Y, X):
            out.append((cy * cx * (-2), (ly, ('G', mu), lx)))
        for (cx, lx), (cy, ly) in itertools.product(X, Y):
            out.append((cx * cy * (4 - d), (lx, ('G', mu), ly)))
        return out
    A = onshell(ap, aminus); B = onshell(bp, bminus)
    terms = [(J3, V(A, B)), (Jg2 * Fr(1, 1) * (1 / (2 * bp)), V(A, gplus)),
             (Jg1 * (1 / (2 * ap)), V(gplus, B)),
             (Jg0 * (1 / (4 * ap * bp)), V(gplus, gplus))]
    total = {}
    for J, lst in terms:
        for coef, word in lst:
            ser = J * coef
            c2 = ser.d.get(2, {})      # coefficient of u^2 = lambda^-2
            for spow, val in c2.items():
                # replace G letter by the generator, keep W letters
                w = tuple(('c', {'+': (0, 1, 0, 0), '-': (1, 0, 0, 0),
                                 'e': (0, 0, -1, 0), 'p': (0, 0, 0, -1)}[l[1]]) if l[0] == 'G'
                          else l for l in word)
                for k, v in angular_average(spow, w, n, (1, 0)).items():
                    total[k] = total.get(k, 0) + val * v
    return {k: v for k, v in total.items() if v != 0}

def Kslash(kin):
    Km = kin['kap']**2 / (2 * kin['Kp'])
    return slash_vec(kin['Kp'], Km, kin['kap'], 0)

def gauss_legendre(nq):
    # nodes/weights on [-1,1] by Newton iteration (floats)
    xs, ws = [], []
    for i in range(1, nq + 1):
        x = math.cos(math.pi * (i - 0.25) / (nq + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, nq + 1):
                p0, p1 = p1, ((2*k - 1) * x * p1 - (k - 1) * p0) / k
            dp = nq * (x * p1 - p0) / (x*x - 1)
            dx = p1 / dp; x -= dx
            if abs(dx) < 1e-15: break
        xs.append(x); ws.append(2 / ((1 - x*x) * dp * dp))
    return xs, ws

def integrated(kin, d, mu, nq=24):
    """A(mu) = int_0^{k+} dl+ (UV coefficient matrix), piecewise Gauss-Legendre (floats)."""
    xs, ws = gauss_legendre(nq)
    tot = {}
    for (lo, hi) in [(Fr(0), kin['Kp']), (kin['Kp'], kin['kp'])]:
        for x, w in zip(xs, ws):
            lp = lo + (hi - lo) * Fr((1 + x) / 2)
            for k, v in uv_coefficient(lp, kin, d, mu).items():
                tot[k] = tot.get(k, 0.0) + float(v) * w * float(hi - lo) / 2
    return tot

def covariance_test(kin, d, nq=24):
    """for each mu: c with K.A(mu) = c K.gamma^mu, and the largest residual"""
    Ks = Kslash(kin)
    out = {}
    for mu in ['+', '-', 'e', 'p']:
        A = integrated(kin, d, mu, nq)
        X = {}
        for wa, ca in Ks.items():
            for wb, cb in A.items():
                for w, c in word_normal(wa + wb).items():
                    X[w] = X.get(w, 0.0) + float(ca) * cb * float(c)
        Y = mat_mul(Ks, gamma_mu(mu))
        k0 = max(Y, key=lambda k: abs(Y[k]))
        c = X.get(k0, 0.0) / float(Y[k0])
        res = max([abs(X.get(k, 0.0) - c * float(Y.get(k, 0))) for k in set(X) | set(Y)] + [0.0])
        out[mu] = (c, res)
    return out

def closed_form(kin, eps, mu):
    """conjectured closed form of A(mu) (2 pi i and couplings stripped, same normalization):
    1/2 (1-eps) gamma^mu for mu = +,-; 1/2 (1-2 eps) gamma^mu transverse; plus
    eps (K-/k+) gamma+ in the mu = - component."""
    Km = kin['kap']**2 / (2 * kin['Kp'])
    if mu in '+-':
        A = {k: v * (1 - eps) / 2 for k, v in gamma_mu(mu).items()}
    else:
        A = {k: v * (1 - 2 * eps) / 2 for k, v in gamma_mu(mu).items()}
    if mu == '-':
        A[(0,)] = A.get((0,), 0) + eps * Km / kin['kp']
    return A

if __name__ == '__main__':
    kins = [dict(kp=Fr(1), km=Fr(-3, 5), kap=Fr(1, 2), Kp=Fr(2, 3)),
            dict(kp=Fr(1), km=Fr(7, 4), kap=Fr(3, 2), Kp=Fr(1, 4)),
            dict(kp=Fr(2), km=Fr(0), kap=Fr(1, 2), Kp=Fr(1, 2)),
            dict(kp=Fr(3, 2), km=Fr(-5), kap=Fr(2), Kp=Fr(1, 3))]
    worst = 0.0
    for kin in kins:
        for eps in [Fr(0), Fr(1, 10), Fr(-1, 10), Fr(1, 5)]:
            for mu in ['+', '-', 'e', 'p']:
                A = integrated(kin, 4 - 2 * eps, mu, 32)
                C = closed_form(kin, eps, mu)
                err = max(abs(A.get(k, 0.0) - float(C.get(k, 0))) for k in set(A) | set(C))
                worst = max(worst, err)
    print(f"closed form  A^mu = 1/2(1-eps) g^mu_par + 1/2(1-2eps) g^mu_perp + eps (K-/k+) nbar^mu g+ :"
          f" max deviation {worst:.1e} over {len(kins)} kinematics x 4 eps x 4 mu")
    assert worst < 1e-10
    print("=> covariant (prop. to gamma^mu) at eps = 0 only; a single scalar tuned mass cannot absorb"
          " the O(eps) part in phase T")
