"""B103, rung N1e, checks on the '++' monomial found by b103_n1e_covariance.py (xi = 1).

(1) the pole formula against direct l^+ quadrature at finite i0 (difference of two t, so the arc term drops);
(2) closed form: int dl^- A^{++} / (-2 pi i) = (sigma/8) sum_j |P_jT|^2 / prod_{i != j}(m_j - m_i);
(3) the eps-dependence with the d-dimensional Dirac algebra and the projector weight 1/(d-2).
"""
import numpy as np
import sympy as sp
from b103_n1e_covariance import run, CASES

# (1)
Pp, PT = np.array([0, .33, -.75]), np.array([[0, 0], [.4, -.14], [.5, .83]])
m, eta, sig, phi = np.array([0, .5, 2.33]), .3, .4, .7
def masses(t):
    v = np.sqrt((1 - sig)*t)*np.array([np.cos(phi), np.sin(phi)])
    return ((PT - v)**2).sum(1) + sig*t - 1j*eta*t
def f(lp, x, M):
    L = [p - lp for p in Pp]
    return L[1]*L[2]/((2*L[0]*(m[0] - x) - M[0])*(2*L[1]*(m[1] - x) - M[1])*(2*L[2]*(m[2] - x) - M[2]))
def pole(x, M):
    mu = m - x
    r = [j for j in range(3) if (mu > 0).sum() == (1 if mu[j] > 0 else 2) and (mu[j] > 0) == ((mu > 0).sum() == 1)][0]
    L = Pp - Pp[r] + M[r]/(2*mu[r])
    return -2j*np.pi*L[1]*L[2]/(2*abs(mu[r])*np.prod([2*L[j]*mu[j] - M[j] for j in range(3) if j != r]))
for x in (.2, 1.3):
    Ma, Mb = masses(20.), masses(60.)
    n = 400000                                      # midpoint rule in theta, l^+ = 50 tan(theta)
    th = (np.arange(n) + .5)*np.pi/n - np.pi/2
    lp = 50*np.tan(th)
    q = ((f(lp, x, Ma) - f(lp, x, Mb))*50/np.cos(th)**2).sum()*np.pi/n
    print('(1) l^- =', x, ' quadrature', np.round(q, 7), ' pole', np.round(pole(x, Ma) - pole(x, Mb), 7))
# (2)
w = sp.symbols('w')
for ext, km, pm in CASES:
    ms, P = [0, km, pm], [(0, 0, 0)] + ext
    c = sum((P[j][1]**2 + P[j][2]**2)/sp.prod([ms[j] - ms[i] for i in range(3) if i != j]) for j in range(3))
    print('(2) ratio to sigma * sum_j:', sp.simplify(run(ext, km, pm, '+', '+')[0]/((1 - w**2)*c)))
# (3)
e = sp.symbols('e'); d = 4 - 2*e
Ae = (-2 + (4 - d))*(-e/(1 - e))*2/(d - 2)       # Dirac weight * C_eps[sigma] * projector, normalised to 1 at e = 0
print('(3) A_eps weight:', sp.factor(Ae), '  A_eps - eps C:', sp.factor(Ae - e*sp.diff(Ae, e).subs(e, 0)),
      '  without the projector:', sp.factor(Ae*(d - 2)/2))
