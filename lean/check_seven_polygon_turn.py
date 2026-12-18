"""Independently recompute the D=7 terminal-turn polygon bounds.

Run with python3 check_seven_polygon_turn.py. The printed C values count
accepted turn words. The geometric reduction to simple polygons, automaton
witnesses and seeded rate require separate proofs in Lean.
"""

from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import re


PROOFS = Path(__file__).resolve().parent / "PEPSProofs"
DATA = PROOFS / "ReadoutContourCountFiniteDLongTenReturnData.lean"
STATES = 1645
WIDTH, STRIDE = 120, 76
LENGTHS = range(19, 76, 2)
CAP = 2602471044928975836134
Z, RATE = Q(739, 2000), Q(67347, 25000)
SEED = 4948489737
# polygonPrefix_through_eighteen in LongPrefixPerimeterEighteen.
PREFIX = (1, 2, 7, 28, 124, 588, 2938, 15268)


def transitions(source):
    """Decode 32 little-endian 11-bit fields per block. Use -1 for rejection."""
    if ("def states : ℕ := 1645" not in source or
            "readField nextBlocks 11 (3 * s + a)" not in source or
            "start := ⟨0, by decide⟩" not in source):
        raise ValueError("Unexpected TenReturnData format")
    table = re.search(r"private def nextBlocks : ℕ → ℕ\s*(.*?)\| _ => 0", source, re.S)
    if table is None:
        raise ValueError("Missing nextBlocks")
    fields = []
    for i, line in enumerate(table[1].strip().splitlines()):
        match = re.fullmatch(r"\s*\| (\d+) => (\d+)", line)
        if not match or int(match[1]) != i:
            raise ValueError(f"Expected nextBlocks index {i}")
        block = int(match[2])
        size = min(32, 3 * STATES - len(fields))
        if size <= 0 or block >> (11 * size):
            raise ValueError(f"Unexpected extra data in nextBlocks {i}")
        for j in range(size):
            t = (block >> (11 * j)) & 2047
            if t > STATES:
                raise ValueError(f"Invalid state {t}")
            fields.append(-1 if t == STATES else t)
    if len(fields) != 3 * STATES:
        raise ValueError("Incomplete nextBlocks table")
    return list(zip(fields[::3], fields[1::3], fields[2::3]))


def quotient(rows):
    """Refine by ordered successor classes. Rejection stays distinct at -1."""
    classes = [0] * len(rows) + [-1]
    while True:
        labels = {}
        refined = []
        for row in rows:
            key = tuple(classes[t] for t in row)
            refined.append(labels.setdefault(key, len(labels)))
        refined.append(-1)
        if classes == refined:
            break
        classes = refined
    small = list(labels)
    for s, row in enumerate(rows):
        for turn, t in enumerate(row):
            if small[classes[s]][turn] != (-1 if t == -1 else classes[t]):
                raise ValueError(f"Transition mismatch at state {s}, turn {turn}")
    return small


def packed_layers(rows, length):
    """Yield the packed distributions at state zero, one per entering heading."""
    if length >= STRIDE or 3**length >= 2**WIDTH:
        raise ValueError("Endpoint collision or possible digit carry")
    shifts = [WIDTH * i for i in (STRIDE + 1, 1, 0, STRIDE)]

    # Keep integer allocations the same size across layers. Otherwise macOS
    # can retain over a GB of freed integers of progressively larger sizes.
    # The extra digit above every reachable endpoint is 3 at each layer.
    # Each shifted successor contributes 1 to it, even for a rejected turn.
    unit = 1 << (WIDTH * (length * (STRIDE + 1) + 1))
    pad = 3 * unit
    masks = [pad ^ (unit >> shift) for shift in shifts]

    def advance(layer):
        # Shift each successor only once. Before shifting, replace the pad
        # by (unit >> shift), still strictly above the current layer's data.
        for row, shift, mask in zip(layer, shifts, masks):
            for i, value in enumerate(row):
                row[i] = (value ^ mask) << shift
        result = []
        for h in range(4):
            right, straight, left = layer[h - 1], layer[h], layer[(h + 1) % 4]
            result.append([right[a] + straight[b] + left[c] for a, b, c in rows] + [pad])
        return result

    # At length zero the entering heading is also the terminal heading.
    # The last entry in each row is the zero contribution for rejection.
    layer = [[pad + int(h != 2)] * len(rows) + [pad] for h in range(4)]
    yield tuple(row[0] - pad for row in layer)
    for _ in range(length):
        layer = advance(layer)
        yield tuple(row[0] - pad for row in layer)


def max_digit(value, length):
    """Scan all digits through length * (stride + 1), including both ends."""
    size = WIDTH // 8
    raw = value.to_bytes(size * (length * (STRIDE + 1) + 1), "little")
    return max(int.from_bytes(raw[i:i + size], "little") for i in range(0, len(raw), size))


def endpoint_counts(rows):
    counts = []
    for j, packed in enumerate(packed_layers(rows, LENGTHS[-1])):
        if j == 55:
            maxima = tuple(max_digit(value, j) for value in packed)
            if max(maxima) != CAP:
                raise ValueError(f"Length 55 maxima changed: {maxima}")
        if j in LENGTHS:
            # The first eastward edge leaves displacement (-1, 0) to close.
            index = (j // 2) * (STRIDE + 1)
            counts.append((packed[0] >> (WIDTH * index)) % (2**WIDTH))
    return counts, maxima


def tail_bound():
    # Perimeter 78 uses 1 initial edge, a 22-turn seed and a 55-turn suffix.
    # Each extra pair of steps contributes (rate * z)^2. From term 200
    # onward the denominator is at least 478.
    ratio = (RATE * Z)**2
    if not 0 < ratio < 1:
        raise ValueError("Geometric remainder does not converge")
    term = 2 * CAP * SEED * Z**78
    total = Q(0)
    for m in range(200):
        total += term / (78 + 2 * m)
        term *= ratio
    return total + term / (478 * (1 - ratio))


def budgets(counts):
    if len(counts) != len(LENGTHS):
        raise ValueError("Expected 29 endpoint counts")
    prefix = sum(c * Z**(4 + 2 * k) for k, c in enumerate(PREFIX))
    middle = sum(2 * c * Z**(j + 1) / (j + 1) for j, c in zip(LENGTHS, counts))
    bounds = (prefix, middle, tail_bound())
    rounded = tuple(ceil(10**6 * x) for x in bounds)
    if any(x > limit for x, limit in zip(rounded, (29421, 2890, 2761))) or sum(rounded) > 35118:
        raise ValueError(f"Polygon budgets exceeded in millionths: {rounded}")
    return rounded


def main():
    rows = transitions(DATA.read_text())
    small = quotient(rows)
    counts, maxima = endpoint_counts(small)
    rounded = budgets(counts)
    print(f"{len(rows)} states, {len(small)} ordered successor classes")
    print("C for j = 19, 21, ..., 75")
    print("[" + ",\n  ".join(map(str, counts)) + "]")
    print("Length 55 maxima for h = 0, 1, 2, 3:", maxima)
    print("Bounds in millionths:", " + ".join(map(str, rounded)), "=", sum(rounded), "<= 35118")


if __name__ == "__main__":
    main()
