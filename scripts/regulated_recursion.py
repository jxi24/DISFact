"""#353. Test B170 in x space with C₂ − 2 C₁ at Q = μr = μf = 1.
The input two-loop singular and finite terms are manufactured by expansion.
Run python3 -I scripts/regulated_recursion.py with SciPy.
"""
from math import exp, gamma, log, log1p, pi
from scipy.integrate import quad
from scipy.special import beta, digamma

CF = 4/3
s = log(4*pi) + digamma(1)


def integrate(f, x):
    return quad(f, x, 1, epsabs=2e-10, epsrel=2e-11, limit=200)[0]


def pole(y):
    # (-P0qq ⊗ 1)(y), with the plus subtraction below y included.
    return -2*CF*(-log(y) + .5 + y + 2*log1p(-y))


def trial(x):
    # Cross-check the lower endpoint subtraction against the defining
    # plus distribution. The below-x contribution has the opposite sign.
    for y in (x, (1+x)/2):
        direct = 2*CF*(quad(lambda u: (1+u*u)/(1-u), 0, y)[0]
                       - integrate(lambda u: (1+u*u)/u, y))
        assert abs(direct-pole(y)) < 1e-10
    # Derivative of the angular factor by direct integration, independently
    # of the Gamma functions used in the regulated subtraction.
    angular = integrate(lambda t: 2*t*(-1-log(t)-log1p(-t)), 0)
    assert abs(angular-1) < 1e-10
    def moment(f):
        return integrate(lambda z: 4*CF*pole(x/z)*f(z), x)
    p = moment(lambda z: 1)
    d = moment(lambda z: s+angular+log(z)-log1p(-z))
    # Synthetic C^(2)(z) = z², paired against φ = 1.
    truth = (1-x*x)/2
    errors = []
    for e in (-.01, -.001, -.0001, -.00001):
        S = (4*pi)**e/gamma(1-e)
        A = 2*(1-e)*beta(2-e, 1-e)
        bare = p/e + s*p + d + truth
        radial = moment(lambda z: exp(e*(log(z)-log1p(-z))))
        new = bare - S**2*A*radial/e
        old = bare - S*p/e
        frozen = bare - S**2*radial/e
        print(f'{x:.2f} {e:9g} {e*bare:12.6f} {new:12.6f} {old:12.6f} {frozen:12.6f}')
        errors.append((new-truth, old-truth-d, frozen-truth-angular*p))
    assert min(abs(p), abs(d)) > .01
    for col in zip(*errors):
        assert abs(col[-1]) < .002*abs(col[0])
        assert abs((10*col[-1]-col[-2])/9) < 2e-5
    assert min(abs(old-truth), abs(frozen-truth)) > .01
    print(f'limits       {p:12.6f} {truth:12.6f} {truth+d:12.6f} {truth+p:12.6f}')


if __name__ == '__main__':
    print('x      epsilon       ε F²    regulated     old    angular frozen')
    for point in (.13, .37, .71):
        trial(point)
