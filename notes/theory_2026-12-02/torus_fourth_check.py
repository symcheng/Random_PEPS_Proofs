"""Exact four-doubled-copy spin certificate at D=7, using only the standard library."""

from fractions import Fraction
from itertools import permutations, product


LABELS = bytes(range(8))
DENOMINATOR = 10_000_000
# Gauge numerators in lexicographic order of the least member of each orbit.
GAUGE_NUMERATORS = (
    10000000, 2843254, 1428572, 884909, 2834956, 928791, 1428572, 2010863,
    597103, 296361, 644425, 212596, 664834, 219398, 2024519, 644425,
    619650, 227336, 812396, 243005, 251886, 809482, 265614, 345620,
    191379, 107963, 293270, 96626, 289396, 97198, 907104, 289383,
    239321, 100035, 345733, 198507, 108860, 289396, 96858, 295959,
    99751, 893333, 243907, 102412, 1428572, 601264, 293307, 3059650,
    751145, 301944, 298258, 580780, 186091, 109793, 100035, 290254,
    97902, 239321, 208456, 100989, 580755, 186085, 576586, 193046,
    290190, 97637, 235952, 100485, 191379, 97198, 97637, 229902,
    235952, 100627, 100627, 208451, 715289, 204082, 65208, 242228,
    66284, 83725, 34434, 34929, 92152, 35334, 86486, 35855,
    294520, 93061, 35825, 86487, 175925, 63006, 65170, 183793,
    67537, 78151, 251155, 82622, 32712, 33066, 79211, 34031,
    34132, 81236, 35032, 59471, 33550, 67862, 34555, 59469,
    184676, 61888, 33385, 78399, 34332, 76036, 78399, 34466,
    34466, 67861, 807284, 264888, 212771, 83971, 87437, 36072,
    69415, 35955, 177880, 69491, 80605, 35499, 35644, 68992,
    573359, 191668, 202462, 80594, 80811, 177876, 64502, 35335,
    35597, 69490, 69411, 35525,
)


def length(perm):
    seen = set()
    cycles = 0
    for x in LABELS:
        if x in seen:
            continue
        cycles += 1
        while x not in seen:
            seen.add(x)
            x = perm[x]
    return 8 - cycles


def inverse(perm):
    return bytes(perm.index(i) for i in LABELS)


def touches_each_pair(perm):
    return all(perm[i] != i or perm[i+1] != i+1 for i in range(0, 8, 2))


def gauge_table(states, numerators):
    # Each relabeling permutes the four replica pairs and swaps within pairs.
    group = [
        bytes(2*p[i]+(j ^ flips[i]) for i in range(4) for j in range(2))
        for p in permutations(range(4)) for flips in product((0, 1), repeat=4)
    ]
    assert len(set(group)) == 384
    changes = [(h, inverse(h)) for h in group]
    weights = {}
    representatives = []
    for perm in states:
        if perm in weights:
            continue
        orbit = {bytes(h[perm[inv[i]]] for i in LABELS) for h, inv in changes}
        assert min(orbit) == perm and weights.keys().isdisjoint(orbit)
        value = numerators[len(representatives)]
        weights.update(dict.fromkeys(orbit, value))
        representatives.append(perm)
    assert len(representatives) == len(numerators) == 148
    assert set(states) == weights.keys()
    return weights, representatives


def prove_row_bounds(dimension=7, numerators=GAUGE_NUMERATORS,
                     caps=(Fraction(61, 50), Fraction(207, 200)), minimum=32712):
    lengths = {bytes(p): length(p) for p in permutations(LABELS)}
    states = [p for p in lengths if touches_each_pair(p)]
    assert len(states) == 37577 and min(lengths[t] for t in states) == 2
    weights, representatives = gauge_table(states, numerators)
    assert all(DENOMINATOR <= weights[t] * dimension**(lengths[t]-2)
               and weights[t] <= DENOMINATOR for t in states)
    assert min(weights.values()) == minimum
    maxima = []
    for k, cap in enumerate(caps, 1):
        # Multiplying a row by the denominator below clears every denominator.
        coefficients = [2**(7-lengths[t]) * weights[t]**(4-k) for t in states]
        edge = [dimension**(k*(7-j)) for j in range(8)]
        largest = Fraction(0)
        for parent in representatives:
            # s.translate(table) computes parent^{-1} composed with s.
            table = bytes.maketrans(LABELS, inverse(parent))
            row = sum(a * edge[lengths[s.translate(table)]]
                      for s, a in zip(states, coefficients))
            denominator = (2**5 * dimension**(7*k) * DENOMINATOR**(4-2*k)
                           * weights[parent]**k)
            largest = max(largest, Fraction(row, denominator))
        assert largest < cap
        maxima.append(largest)
    return tuple(maxima)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to execute the integer comparisons.")
    for k, value in enumerate(prove_row_bounds(), 1):
        print(f"H{k} = {value} (approximately {float(value):.10f})")
