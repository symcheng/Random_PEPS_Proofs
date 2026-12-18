"""Small exact checks for the marked-bond calculation in CheckerboardSevenBondCycles.

Compare every subset for a deterministic sample of endpoint pairs, then check
one noncommuting pair directly in the Hermitian Pauli basis. No orbit tables
are generated here. Full spin-row verification is a separate task.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import runpy


SOURCE = (Path(__file__).resolve().parents[1] / "notes" / "theory_2026-12-03"
          / "checkerboard_mask_kernel.py")
paper = runpy.run_path(str(SOURCE))
length = paper["length"]
restricted = paper["restricted"]
SLOTS = tuple(range(8))


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def cycles(p):
    seen = set()
    for start in range(len(p)):
        if start in seen:
            continue
        cycle = []
        j = start
        while j not in seen:
            seen.add(j)
            cycle.append(j)
            j = p[j]
        if j != start:
            raise ValueError("Invalid permutation")
        yield cycle


def free_value(d, x, y, mask):
    # CheckerboardSeven.wiring crosses each free pair before applying x and y⁻¹.
    step = tuple(x) + tuple(8 + j for j in inverse(y))
    wire = [step[j ^ 8] if mask & (1 << ((j % 8) // 2)) else step[j] for j in range(16)]
    return Fraction(d) ** (len(list(cycles(wire))) + 2 * bin(mask).count("1") - 16)


def sectors(d, x, y):
    free = [free_value(d, x, y, p) for p in range(16)]
    return [sum((-1) ** (bin(i).count("1") - bin(j).count("1")) * free[j]
                for j in range(16) if j & i == j) for i in range(16)]


def paper_sectors(d, x, y):
    values = []
    for mask in range(16):
        u, v = restricted(x, mask), restricted(y, mask)
        inv = inverse(u)
        distance = length(tuple(inv[j] for j in v))
        values.append(Fraction(d) ** (length(u) + length(v) - distance - length(x) - length(y)))
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if i & bit:
                values[i] -= values[i ^ bit]
    return values


def pauli_trace(labels, paths, transpose):
    # P = i^(xz) X^x Z^z. Track the phase mod 4 and the basis bit along each cycle.
    phase = 0
    for path in paths:
        bit = parity = 0
        for j in path:
            x, z = labels[j] & 1, labels[j] >> 1
            phase += (-1 if transpose else 1) * x * z + 2 * z * bit
            bit ^= x
            parity ^= z
        if bit or parity:
            return 0, 0
    return phase % 4, 2 ** len(paths)


def pauli_sectors(x, y):
    left, right = list(cycles(x)), list(cycles(y))
    values = [0] * 16
    for b in product(range(4), repeat=8):
        left_phase, a = pauli_trace(b, left, False)
        if a:
            mask = sum(1 << j for j in range(4) if b[2 * j] or b[2 * j + 1])
            right_phase, c = pauli_trace(b, right, True)
            phase = left_phase + right_phase
            if c and phase % 2:
                raise ValueError("Unexpected imaginary product of endpoint traces")
            values[mask] += a * c * (-1) ** (phase // 2)
    return [Fraction(value, 2**16) for value in values]


def check():
    rng = Random(725)
    x, y = (1, 2, 3, 4, 5, 6, 7, 0), (2, 4, 1, 5, 7, 6, 0, 3)
    endpoints = [SLOTS, x, y, inverse(x), inverse(y), SLOTS[::-1],
                 (1, 0, 3, 2, 5, 4, 7, 6), (2, 1, 4, 3, 6, 5, 0, 7)]
    pairs = list(product(endpoints, repeat=2))
    pairs.extend((tuple(rng.sample(SLOTS, 8)), tuple(rng.sample(SLOTS, 8))) for _ in range(64))
    for a, b in pairs:
        if sectors(7, a, b) != paper_sectors(7, a, b):
            raise ValueError(f"Mismatch for D=7, {a}, {b}")
    if sectors(2, x, y) != pauli_sectors(x, y):
        raise ValueError("Pauli calculation disagrees with the cycle formula")
    print(f"Matched {len(pairs)} D=7 pairs × 16 sectors and 4^8 D=2 Pauli assignments.")


if __name__ == "__main__":
    check()
