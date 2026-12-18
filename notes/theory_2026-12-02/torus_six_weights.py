"""Certificates for the local fourth moment and positive shape estimates at D=6."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
spin = run_path(str(HERE / "torus_fourth_check.py"))
contour = run_path(str(HERE / "torus_below_twelve_check.py"))


def unit_log_bounds(x):
    """Enclose log(x) on [1,2] by the atanh series and a geometric tail."""
    y = (x-1)/(x+1)
    lower = 2*sum(y**(2*j+1)/(2*j+1) for j in range(25))
    return lower, lower + 2*y**51/(51*(1-y*y))


@lru_cache(maxsize=None)
def log_bounds(x):
    x = F(x)
    assert x > 0
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**shift:
        shift -= 1
    lower, upper = unit_log_bounds(x/F(2)**shift)
    lo2, hi2 = unit_log_bounds(F(2))
    offsets = (shift*lo2, shift*hi2)
    return lower+min(offsets), upper+max(offsets)


def less_than(factors, limit):
    """Prove a strict product bound using outward rational log intervals."""
    upper = 0
    for base, power in factors:
        lo, hi = log_bounds(base)
        upper += max(power*lo, power*hi)
    return upper < log_bounds(limit)[0]

# Entries follow the same orbit order as the D=7 certificate.
GAUGE_NUMERATORS = (
    10000000, 3332099, 1666667, 1217913, 3325402, 1278537, 1666667, 2395951,
    830738, 419923, 901717, 347517, 931510, 358813, 2426035, 901717,
    865277, 371560, 1112685, 345351, 405643, 1109304, 427622, 493201,
    313355, 182542, 476650, 183547, 471995, 185060, 1262515, 470622,
    390646, 190389, 493668, 325114, 184221, 471995, 184430, 483498,
    190110, 1248238, 398917, 195151, 1666667, 841413, 478090, 3664642,
    1049708, 492083, 424849, 821087, 307199, 185968, 190389, 474606,
    186773, 390646, 343292, 192698, 821035, 307184, 810440, 318729,
    474357, 186234, 386702, 191694, 313355, 185060, 186234, 376427,
    386702, 192039, 192039, 343280, 1003096, 277778, 110746, 343213,
    113121, 140491, 68980, 70023, 155215, 70880, 146135, 72005,
    415399, 156766, 71910, 146136, 286408, 120749, 124886, 299908,
    129304, 147365, 404023, 155696, 72605, 73522, 151041, 75629,
    75925, 155089, 77906, 114922, 74707, 130609, 76944, 114917,
    303013, 119511, 74336, 150017, 76442, 145451, 150017, 76756,
    76756, 130604, 1107127, 426054, 347529, 160223, 164668, 80181,
    133744, 80047, 293151, 133898, 154364, 79076, 79405, 132997,
    802144, 314649, 331943, 154312, 154724, 293141, 124484, 78714,
    79273, 133894, 133733, 79157,
)
H1, H2 = F(267, 200), F(521, 500)
C1, C2 = F(7, 5), F(527, 500)
S = F(999, 1000)
GAMMA, E = S/4, 1-S/4
Q = 2*S/E


def upper_cost(shape, cap):
    """Shift the Gamma argument; bound the last inverse moment at order three."""
    end = 180
    # Shift to a larger shape, then interpolate at orders two and three.
    ratio = prod(F(j)/(j-Q) for j in range(shape, end))
    scale = 10**10
    ratio = F(-(-ratio.numerator*scale // ratio.denominator), scale)
    second = F(end**2, (end-1)*(end-2))
    third = second*F(end,end-3)
    return less_than([(F(shape,end), 2*S), (ratio, E),
                      (second,3*E-2*S), (third,2*S-2*E)], cap)


def check_profiles():
    # After paying the two certified deletion costs directly, every term is
    # bounded by X**n * T**b * c2**beta apart from uniform cut corrections.
    c1, c2 = C1, C2
    x = [(H2/4, GAMMA), (c2, 1)]
    t = [(F(6), -S/2), (H1/H2, GAMMA/2), (c1/c2, F(1, 2))]
    z0, z, y, v = contour["Z"], F(47,100), F(5,8), F(11,200)
    assert less_than([(y, -2*v), (c2, -1)], F(1))
    cap = F(1999,2000)
    area_count = F(2263,500)   # strictly above the published 4.5252 bound
    for density, area, edge, increasing in [
        (F(79,100), 1+contour["G_MAX"], z0, True),
        (F(183,100), area_count, F(1), False),
    ]:
        # Interpolate a perimeter-only or area-only bound with the turn count.
        base = x + [(area, 1-v), (F(21,20), v)]
        slope = t + [(c2, 1), (edge, v-1), (z, -v)]
        assert less_than([(a,-b) for a,b in slope] if increasing else slope, F(1))
        assert less_than(base+[(a,b*density) for a,b in slope], cap)
    # The very profile used in the old impossibility proof can be covered
    # by the area count once the sharper upper bounds on inverse moments are used.
    assert less_than(x+[(area_count,1)]+[(a,b*F(9,5)) for a,b in t]
                     +[(c2,F(67,50))], F(499,500))
    print("Area factors <0.9995 for b/n <=0.79 or >=1.83,")
    print("and <0.998 for b/n >=1.8 and (b-beta)/n >=0.46.")


def certify():
    k1, k2 = spin["prove_row_bounds"](6, GAUGE_NUMERATORS, (H1,H2), 68980)
    assert upper_cost(12, C1) and upper_cost(72, C2)
    check_profiles()
    print(f"D=6 spin rows {float(k1):.9f}, {float(k2):.9f}; both rational caps verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to execute the exact comparisons.")
    certify()
