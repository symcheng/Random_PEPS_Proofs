"""Certified inverse moments for a dimer retaining its internal and donated spectra."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, prod

ORDER = Q(8, 3)
PRECISION = 10**12


@lru_cache(None)
def partitions(size, largest):
    if not size:
        return [()]
    return [(part,) + rest for part in range(min(largest, size), 0, -1)
            for rest in partitions(size-part, part)]


@lru_cache(None)
def character(shape, cycles):
    """Murnaghan--Nakayama via single bead moves in a beta set."""
    if not cycles:
        return int(not shape)
    rows = len(shape)
    beads = tuple(value+rows-i-1 for i, value in enumerate(shape))
    step = cycles[0]
    total = 0
    for pos, value in enumerate(beads):
        target = value-step
        if target < 0 or target in beads:
            continue
        new = sorted(beads[:pos] + (target,) + beads[pos+1:], reverse=True)
        partition = tuple(x-rows+i+1 for i, x in enumerate(new) if x-rows+i+1)
        sign = (-1)**sum(target < x < value for x in beads)
        total += sign * character(partition, cycles[1:])
    return total


@lru_cache(None)
def schur_weight(rows, cols, shape):
    hooks = prod(v-j+sum(w > j for w in shape[i+1:])
                 for i, v in enumerate(shape) for j in range(v))
    numerator = prod((rows+j-i)*(cols+j-i)
                     for i, v in enumerate(shape) for j in range(v))
    assert numerator % hooks == 0
    return numerator//hooks


@lru_cache(None)
def wishart_traces(rows, cols, cycles):
    """E product Tr(rho^j) for a trace-one complex Wishart."""
    if rows == 1 or not cycles:
        return Q(1)
    size = sum(cycles)
    value = sum(character(lam, cycles)*schur_weight(rows, cols, lam)
                for lam in partitions(size, size) if len(lam) <= min(rows, cols))
    return Q(value, prod(range(rows*cols, rows*cols+size)))


@lru_cache(None)
def scalar_central(dim, rows, columns, gifts, degree):
    """Center the conditionally weighted independent mean-one Gamma variables."""
    total = Q()
    for cycle in partitions(degree, degree):
        if 1 in cycle:
            continue
        centralizer = prod(factorial(v)*j**v for j, v in Counter(cycle).items())
        terms = Q(factorial(degree)//centralizer, rows**(degree-len(cycle)))
        terms *= wishart_traces(2, dim, cycle)**gifts
        if columns:
            terms *= wishart_traces(dim, columns, cycle)
        total += terms
    return total


@lru_cache(None)
def angular_central(dim, rows, columns, gifts, degree):
    dimension = (dim if columns else 1)*2**gifts
    def raw(j):
        value = sum(comb(j, i)*scalar_central(dim, rows, columns, gifts, i)
                    for i in range(j+1))
        size = rows*dimension
        return value * Q(size**j, prod(range(size, size+j)))
    return sum((-1)**(degree-j)*comb(degree, j)*raw(j) for j in range(degree+1))


def root_upper(value, index):
    assert value >= 0
    if not value:
        return Q()
    target = value.numerator*PRECISION**index//value.denominator
    if index == 2:
        return Q(1+isqrt(target), PRECISION)
    assert index == 3
    low, high = 0, 1 << ((target.bit_length()+2)//3)
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 > target:
            high = mid
        else:
            low = mid
    return Q(low+1 if high**3 > target else high+1, PRECISION)


@lru_cache(None)
def radial(size, order):
    if order == int(order):
        t = int(order)
        assert t < size
        return Q(size**t, prod(range(size-t, size)))
    assert order == ORDER and size > order
    # Interpolate at a large shape, then transport the ratio down exactly.
    end = max(size, 2048)
    shape_ratio = Q(3**(end-size)*prod(range(size, end)),
                    prod(3*j-8 for j in range(size, end)))
    cube = (radial(end, 2)*radial(end, 3)**2
            * Q(size, end)**8 * shape_ratio**3)
    return root_upper(cube, 3)


def beta_inverse(rows, dim, order):
    assert rows > order
    return Q(prod(rows*dim-j for j in range(1, order+1)),
             dim**order*prod(rows-j for j in range(1, order+1)))


@lru_cache(None)
def dimer_inverse(dim, rows, columns, gifts, order=ORDER):
    """columns==0 denotes a singleton. Use Taylor at one after radial division."""
    if not gifts and not columns:
        return radial(rows, order)
    dimension = (dim if columns else 1)*2**gifts
    t = -(-order.numerator//order.denominator)
    r = 8
    def rising_coefficient(j):
        return prod((order+i)/(i+1) for i in range(j))
    def angular_inverse(k):
        options = []
        if rows > k:
            options.append(beta_inverse(rows, dimension, k))
        if columns > k and rows*dim > k:
            # Split gifts into pure components. Exchange the two Gaussian ends.
            options.append(radial(rows*dim, k)*beta_inverse(columns, dim, k)
                           /radial(rows*dimension, k))
        return min(options)
    polynomial = sum((-1)**j*rising_coefficient(j)*angular_central(dim, rows, columns, gifts, j)
                     for j in range(r))
    correction = root_upper(angular_central(dim, rows, columns, gifts, 2*r), 2)
    correction *= sum(comb(r+j-1, j)*root_upper(angular_inverse(2*(t-j)), 2)
                      for j in range(t))
    if order != t:
        assert t-order == Q(1, 3)
        correction *= root_upper(Q(dimension), 3)
    value = polynomial+correction
    assert value > 0
    return value*radial(rows*dimension, order)*(radial(dim*columns, order) if columns else 1)
