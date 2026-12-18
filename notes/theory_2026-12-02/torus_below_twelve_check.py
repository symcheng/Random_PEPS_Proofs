"""Exact checks for the square-torus norm bound at D=9,10,11."""

from collections import Counter
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "theory_2026-12-01"
Z, G_MAX = F(739, 2000), F(35118, 10**6)
U, P, S_HALF = F(187, 500), F(2381, 5000), F(999, 2000)


def counts(filename, indices):
    pairs = [tuple(map(int, row.split())) for row in
             (DATA / filename).read_text().splitlines()]
    assert [k for k, _ in pairs] == list(indices)
    return dict(pairs)


def closure_cap():
    """Number of self-avoiding 12-step completions to a specified endpoint."""
    endpoints = Counter()
    occupied = {(0, 0)}

    def visit(x, y, remaining):
        if remaining == 0:
            endpoints[x, y] += 1
            return
        for point in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
            if point not in occupied:
                occupied.add(point)
                visit(*point, remaining-1)
                occupied.remove(point)

    visit(0, 0, 12)
    assert sum(endpoints.values()) == 324932
    assert max(endpoints.values()) == 3712
    return max(endpoints.values())


def polygon_bound():
    polygons = counts("seam_polygon_counts.tsv", range(4, 111, 2))
    walks = counts("ray_pin_walk_counts.tsv", range(72))
    cap = closure_cap()
    prefix = sum(count * Z**length for length, count in polygons.items())
    block = F(walks[71], 4)
    ratio = block * Z**70
    assert ratio < 1
    tail = F(0)
    for length in range(112, 182, 2):
        blocks, remainder = divmod(length-13, 70)
        tail += cap * walks[remainder+1] * block**blocks * Z**length / (2*length)
    assert prefix + tail/(1-ratio) < G_MAX


def less_than(factors, limit):
    """Compare a positive product with rational exponents by clearing powers."""
    power = 1
    for _, exponent in factors:
        power = power * exponent.denominator // gcd(power, exponent.denominator)
    return prod(F(base)**int(exponent*power) for base, exponent in factors) < limit**power


def spin(d):
    return 1 + F(5, 2*d) + F(9, 2*d*d) + F(3, d**3)


def inverse(d):
    return F((2*d)**4, prod(2*d-k for k in range(1, 5)))


def verify_dimension(d, area_cap=None):
    b2 = inverse(d*d)
    h, j = spin(d)/spin(d*d), inverse(d)/b2
    area = [(spin(d*d)*b2/2, S_HALF), (P, -U), (1+G_MAX, 1-U)]
    if area_cap is None:
        assert less_than([(base, -power) for base, power in area], F(1, 1)/F(1012, 1000))
        print("D=8: with the same parameter and polygon bounds the certified area majorant exceeds 1.012")
        return
    assert less_than(area, area_cap)
    for a in (F(0), F(1)):
        edge = [(d, -S_HALF), (h*j, S_HALF/2), (Z, U-1),
                (b2, a*S_HALF), (1-P, -a*U), (j, (1-a)*S_HALF)]
        assert less_than(edge, F(1))
    print(f"D={d}: both boundary factors < 1; planar area factor < {area_cap}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to execute the certificate comparisons.")
    polygon_bound()
    print("Maximum 12-step endpoint count = 3712; G(739/2000) < 0.035118")
    verify_dimension(8)
    for dimension, cap in [(9, F(9995, 10000)), (10, F(991, 1000)),
                           (11, F(985, 1000))]:
        verify_dimension(dimension, cap)
