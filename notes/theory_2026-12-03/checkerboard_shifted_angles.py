"""Finite inverse-moment upper bounds after a rational shift of the angular variable."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod
from pathlib import Path
from runpy import run_path

original = run_path(str(Path(__file__).with_name('checkerboard_seven_angles.py')))
ORDER = original['ORDER']
radial = original['radial']
root_upper = original['root_upper']


@lru_cache(None)
def fractional_radius(size):
    """Bound the large-shape endpoint by its log-Gamma Taylor integral."""
    assert size > ORDER
    end = max(size, 8192)
    q = ORDER
    v = (q*(Q(1,end)+Q(1,end**2))
         + q**2*(1/(end-q)+1/(end-q)**2))/2
    assert v < 1
    endpoint = 1+v+v**2/(2*(1-v/3))
    ratio = Q(3**(end-size)*prod(range(size,end)), prod(3*j-8 for j in range(size,end)))
    return root_upper(endpoint**3 * Q(size,end)**8 * ratio**3,3)


@lru_cache(None)
def shifted_inverse(dim, rows, columns, gifts, center, degree):
    """Bound the inverse moment at order 8/3. The Taylor center is rational."""
    assert isinstance(center, Q) and 0 < center and degree >= 2 and degree % 2 == 0
    if not gifts and not columns:
        return fractional_radius(rows)
    dimension = (dim if columns else 1)*2**gifts
    assert center <= dimension
    central = original['angular_central']
    def shifted_central(n):
        return sum(comb(n,k)*(1-center)**(n-k)*central(dim,rows,columns,gifts,k)
                   for k in range(n+1))/center**n
    def shifted_inverse_even(k):
        options = []
        if rows > k:
            options.append(original['beta_inverse'](rows,dimension,k))
        if columns > k and rows*dim > k:
            options.append(radial(rows*dim,k)*original['beta_inverse'](columns,dim,k)
                           /radial(rows*dimension,k))
        assert options
        return center**k*min(options)
    polynomial = Q(0)
    coefficient = Q(1)
    for k in range(degree):
        polynomial += (-1)**k * coefficient * shifted_central(k)
        coefficient *= (ORDER+k)/(k+1)
    correction = root_upper(shifted_central(2*degree),2)
    correction *= sum(comb(degree+j-1,j)*root_upper(shifted_inverse_even(2*(3-j)),2)
                      for j in range(3))
    correction *= root_upper(Q(dimension)/center,3)
    upper = polynomial + correction
    assert upper > 0
    return (upper * root_upper(center**-8,3) * fractional_radius(rows*dimension)
            * (fractional_radius(dim*columns) if columns else 1))
