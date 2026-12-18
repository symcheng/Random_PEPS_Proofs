"""Reproduce the directed arithmetic of the D=7 Lean window test.

This is an independent check of signs, precision and indexing against the
manuscript coefficients. Only the full Lean kernel run establishes the theorem.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import floor, lcm
import re
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "notes" / "theory_2026-12-03"
SCALE = 10**12
DEN = lcm(*range(1, 32, 2))


def unit_log(x):
    """Evaluate the 16-term atanh polynomial over a common denominator."""
    u = x.numerator - x.denominator
    v = x.numerator + x.denominator
    a, b = u**2, v**2
    # Homogeneous polynomial in a,b, starting at the highest a-power.
    acc, power = 0, 1
    for d in range(31, 0, -2):
        acc = acc * a + (DEN // d) * power
        power *= b
    lo = Q(2 * u * acc, DEN * v**31)
    return lo, lo + Q(2 * u**33, v**31 * (b - a))


LOG_TWO = unit_log(Q(2))


@lru_cache(None)
def interval(x):
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    if Q(2)**shift > x:
        shift -= 1
    r = x / Q(2)**shift
    if not 1 <= r < 2:
        raise ValueError(("log scaling", x, shift))
    lo, hi = unit_log(r)
    return lo + shift * LOG_TWO[shift < 0], hi + shift * LOG_TWO[shift >= 0]


@lru_cache(None)
def below(coefficient, x):
    return Q(floor(coefficient * interval(x)[coefficient < 0] * SCALE), SCALE)


def strip_bound(laws, compatible):
    @lru_cache(None)
    def end(i, color, middle, right):
        line = laws[i][3][color][middle]
        return Q(sum(line[z] for z in right), sum(line))

    @lru_cache(None)
    def strip(i, color, cols):
        _, h, _, matrices = laws[i]
        left, middle, right = cols
        if len(right) == 2**h:
            return Q(0)

        def conditional(x):
            line = matrices[color][x]
            return (sum(line[y] * end(i, 1 - color, y, right) for y in middle)
                    / sum(line[y] for y in middle))

        p = min(map(conditional, left))
        if not 0 < p <= 1:
            raise ValueError(("conditional", i, color, cols, p))
        r = Q(floor(p * SCALE), SCALE) or p
        return below(1, r) / h

    @lru_cache(None)
    def columns(h, w):
        return tuple(compatible(w[j:3*h:3]) for j in range(3))

    def evaluate(i, c, w):
        return strip(i, c, columns(laws[i][1], w))

    return evaluate


def check():
    reference = run_path(str(PAPER / "checkerboard_seven_check.py"))
    row = run_path(str(PAPER / "checkerboard_seven_data.py"))["ROW"]
    dual = row["dual"]
    laws = row["laws"]
    strip = strip_bound(laws, reference["compatible"])
    seen = set()
    total, worst, witness = 0, None, None
    for w, color, group, f, turn, boundary in reference["windows"]():
        # Nonlog terms are the negative of the paper's dual contribution.
        fixed = -sum(dual.get(k, 0) * v for k, v in f.items())
        score = -below(Q(boundary, 2), Q(7))
        for name, law in laws.items():
            if law[0] == "polygon":
                u = Q(law[1], 1000)
                cost = (below(boundary, Q(739, 2000)) + below(turn / 4, u)
                        + below(-f["area"], 1 + u * Q(35118, 10**6)))
            else:
                cost = sum(strip(name, color, v) for v in group) / len(group)
            fixed -= dual[name] * cost
        score += Q(fixed, 10**7)
        if score > Q(1, 10**6):
            raise ValueError(("cost", w, color, score))
        if worst is None or score > worst:
            worst, witness = score, (w, color)
        total += 1
        for v in group:
            # Lean starts at the bottom row. Each row keeps its left-to-right order.
            digits = "".join(map(str, v[6:] + v[3:6] + v[:3]))
            seen.add((int(digits, 3), color))
    if (total, len(seen)) != (1636, 3012):
        raise ValueError(("coverage", total, len(seen)))
    if sum(1 for k, _ in seen if 27 * 20 <= k < 27 * 21) != 2:
        raise ValueError("sample batch changed")

    source = (HERE / "PEPSProofs" / "CheckerboardSevenBondBatches.lean").read_text()
    example = re.search(r"windowQ (false|true) !\[([012,]+)\] = (\d+) / (\d+)", source)
    if not example:
        raise ValueError("missing Lean regression example")
    color, word, num, den = example.groups()
    word = tuple(map(int, word.split(",")))
    if worst != Q(int(num), int(den)) or witness != (word[6:] + word[3:6] + word[:3], int(color == "true")):
        raise ValueError(("maximum differs from Lean example", witness, worst))
    print(f"{total} orbits, {len(seen)} colored words. Maximum {worst} at {witness}.")
    print("Minimum slack:", Q(1, 10**6) - worst)


if __name__ == "__main__":
    check()
