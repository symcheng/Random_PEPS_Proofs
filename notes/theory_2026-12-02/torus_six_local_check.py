"""Certified conditional inverse-moment costs of a Gaussian path at D=6."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, prod


D = 6
S = F(999, 1000)
E = 1 - S/4
POWERS = (3*E-2*S, 2*S-2*E)


def falling(n, k):
    return prod(range(n-k+1, n+1))


def rising(n, k):
    return prod(range(n, n+k))


def radial(n, t):
    """Inverse moment of a unit-mean Gamma(n) variable."""
    return F(n**t, falling(n-1, t))


def partitions(n, rows, largest):
    if rows == 0:
        if n == 0:
            yield ()
        return
    for k in range(min(n, largest), (n+rows-1)//rows-1, -1):
        for rest in partitions(n-k, rows-1, k):
            yield (k,) + rest


@lru_cache(None)
def angular_moments(a, b, degree):
    """Moments of Tr(rho_a rho_b) under two independent normalized Wisharts."""
    den = prod(factorial(i) for i in range(D))
    moments = []
    for n in range(degree+1):
        total = 0
        for part in partitions(n, min(a, b, D), n):
            lam = part + (0,)*(D-len(part))
            shifts = [l+D-i-1 for i, l in enumerate(lam)]
            vand = prod(x-y for i, x in enumerate(shifts) for y in shifts[i+1:])
            unitary_dim = vand // den
            symmetric_dim = factorial(n)*vand // prod(factorial(x) for x in shifts)
            content = prod(rising(a-i, l)*rising(b-i, l)
                           for i, l in enumerate(lam))
            total += unitary_dim*symmetric_dim*content
        moments.append(F(total, rising(a*D, n)*rising(b*D, n)))
    return moments


def sqrt_upper(x):
    scale = 10**30
    assert x >= 0
    return F(1+isqrt(x.numerator*scale**2 // x.denominator), scale)


def high_rank_pair(a, b, t):
    # For X=D Tr(rho_a rho_b), Taylor-expand X^-t at 1 to degree r-1.
    a, b = sorted((a, b))
    r = 10
    moments = angular_moments(a, b, 2*r)
    def central(m):
        return sum(comb(m, j)*(-D)**j*moments[j] for j in range(m+1))
    partial = sum(comb(t+j-1, j)*central(j) for j in range(r))
    # Cauchy--Schwarz on each remainder term. Rank-one conditioning
    # bounds E X^-k by the corresponding D-scaled beta inverse moment.
    correction = 0
    for j in range(t):
        k = 2*(t-j)
        beta = F(falling(D*b-1, k), D**k*falling(b-1, k))
        correction += comb(r+j-1, j)*sqrt_upper(central(2*r)*beta)
    return radial(a*D, t)*radial(b*D, t)*(partial+correction)


def two_column_pair(r, t):
    term = total = F(1)
    m = 128
    for j in range(m):
        term *= F((t+2*j)*(t+2*j+1)*(2*j+3)*(2*j+1),
                  (2*j+1)*(2*j+2)*(2*D+2*j+1)*(2*r+2*j+1))
        total += term
    # Each successive ratio is <= (j+1)/(j+3) for D=6, r>=2, t<=3.
    # It suffices to take r=2,t=3: the numerator of the difference
    # after clearing denominators is 12j^3+48j^2+49j+11.
    tail = term*(m+1)
    return radial(2*D, t)*radial(2*r, t)*(total+tail)


def pair_upper(a, b, t):
    if min(a, b) == 2:
        return two_column_pair(max(a, b), t)
    return high_rank_pair(a, b, t)


def rounded_cost(upper):
    """Round the product of rational powers up, using integer comparisons."""
    denom = 10**5
    exp_denom = 4000
    upper = [F(-(-x.numerator*10**10 // x.denominator), 10**10) for x in upper]
    value = prod(x**int(y*exp_denom) for x, y in zip(upper, POWERS))
    assert all((y*exp_denom).denominator == 1 for y in POWERS)
    lo, hi = denom, 2*denom
    while F(hi, denom)**exp_denom <= value:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if F(mid, denom)**exp_denom > value:
            hi = mid
        else:
            lo = mid
    return F(hi, denom)


def exported_cost(a, k):
    return rounded_cost([pair_upper(a, k, t)/radial(a*D, t) for t in (2, 3)])


def two_donors(h, l, k):
    def ordered(first, second):
        r = min(first, D)
        upper = []
        for t in (2, 3):
            lhs = pair_upper(first, k, t)/radial(first*D, t)
            rhs = pair_upper(second, k*r, t)/radial(second*D, t)
            upper.append(lhs*rhs/radial(k*r, t))
        return rounded_cost(upper)
    return min(ordered(h, l), ordered(l, h))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the inequalities.")
    sources = (2, 12, 72)
    probes = (2, 12, 72, 432)
    initial = [rounded_cost([radial(D*a, t) for t in (2, 3)]) for a in sources]
    assert initial == [F(n, 10**5) for n in (141226, 105423, 100873)]
    print("initial (a=2,12,72):", [float(v) for v in initial])
    print("previous a, costs for k=2,12,72,432")
    targets = ((526108, 122218, 103275, 100536),
               (163726, 108090, 101293, 100214),
               (144590, 105861, 100944, 100157))
    for a, row in zip(sources, targets):
        costs = [exported_cost(a, k) for k in probes]
        assert costs == [F(n, 10**5) for n in row]
        print(a, [float(v) for v in costs])
    print("two donors (2,2), (2,12), (12,12)")
    targets = ((245968, 141690, 125311), (114463, 105889, 103856),
               (102233, 100954, 100631))
    for k, row in zip((2, 12, 72), targets):
        costs = [two_donors(h, l, k) for h, l in ((2, 2), (2, 12), (12, 12))]
        assert costs == [F(n, 10**5) for n in row]
        print(k, [float(v) for v in costs])
