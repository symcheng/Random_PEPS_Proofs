"""Integer eight-slot edge kernels, grouped by the symmetries of four replica pairs."""
from functools import lru_cache
from itertools import permutations, product

LABELS = bytes(range(8))


def length(permutation):
    seen = set()
    cycles = 0
    for i in range(8):
        if i in seen:
            continue
        cycles += 1
        while i not in seen:
            seen.add(i)
            i = permutation[i]
    return 8 - cycles


def restricted(permutation, mask):
    result = bytearray(LABELS)
    for i in LABELS:
        if mask & (1 << (i // 2)):
            j = permutation[i]
            while not mask & (1 << (j // 2)):
                j = permutation[j]
            result[i] = j
    return bytes(result)


@lru_cache(None)
def monotone_value(packed, total_length, dim):
    """Decode sum of signed-sector absolute values at D^2=256 and test d/d(1/D)."""
    coefficients = []
    while packed:
        digit = packed % 256
        if digit >= 128:
            digit -= 256
        assert abs(digit) <= 81
        coefficients.append(digit)
        packed = (packed-digit)//256
    assert coefficients and coefficients[-1] > 0
    leading = total_length-2*(len(coefficients)-1)
    assert leading >= 0
    derivative = [(leading+2*j)*value for j, value in enumerate(reversed(coefficients))]
    while derivative and derivative[0] == 0:
        derivative.pop(0)
    if derivative:
        assert derivative[0] > 0
        # For 0 <= z=1/D² <= 1/36, keep the constant and all negative coefficients.
        power = 36**(len(derivative)-1)
        lower = derivative[0]*power
        for value in derivative[1:]:
            power //= 36
            lower += min(0, value)*power
        assert lower >= 0, (coefficients, total_length)
    return sum(a*dim**(2*j) for j, a in enumerate(coefficients))


@lru_cache(None)
def orbit_masses(dim, prove_monotonicity=False):
    """Count each integer edge numerator at fixed parent and child orbits."""
    from collections import Counter
    lengths = {bytes(s): length(s) for s in permutations(LABELS)}
    states = [t for t in lengths if all(t[i] != i or t[i+1] != i+1 for i in range(0, 8, 2))]
    symmetries = [bytes(2 * a[j] + (k ^ f[j]) for j in range(4) for k in range(2))
                  for a in permutations(range(4)) for f in product(range(2), repeat=4)]
    conjugations = [(s, bytes(s.index(i) for i in LABELS)) for s in symmetries]
    orbit = {}
    reps = []
    for t in states:
        if t not in orbit:
            images = {bytes(s[t[g[i]]] for i in LABELS) for s, g in conjugations}
            assert min(images) == t and orbit.keys().isdisjoint(images)
            orbit.update(dict.fromkeys(images, len(reps)))
            reps.append(t)
    assert len(states) == 37577 and len(reps) == 148
    groups = [orbit[t] for t in states]
    restricted_rows = [[restricted(t, mask) for t in states] for mask in range(16)]
    alphabets = list(map(set, restricted_rows))
    powers = [dim**j for j in range(15)]
    evaluation = [16**j for j in range(15)] if prove_monotonicity else powers
    checked = set()
    rows = []
    for x in reps:
        cumulative = []
        for mask, candidates, words in zip(range(16), alphabets, restricted_rows):
            u = restricted(x, mask)
            inverse = bytes.maketrans(LABELS, bytes(u.index(i) for i in LABELS))
            values = {v: evaluation[lengths[u] + lengths[v] - lengths[v.translate(inverse)]]
                      for v in candidates}
            cumulative.append(list(map(values.__getitem__, words)))
        # Mobius inversion on the four pair flags.
        for bit in (1, 2, 4, 8):
            for mask in range(16):
                if mask & bit:
                    cumulative[mask] = [a - b for a, b in
                                        zip(cumulative[mask], cumulative[mask ^ bit])]
        counts = [Counter() for _ in reps]
        scales = [powers[14 - lengths[x] - lengths[y]] for y in reps]
        for j, sectors in zip(groups, zip(*cumulative)):
            raw = sum(map(abs, sectors))
            if prove_monotonicity:
                total = lengths[x]+lengths[reps[j]]
                checked.add((raw, total))
                raw = monotone_value(raw, total, dim)
            numerator = scales[j] * raw
            counts[j][numerator] += 1
        rows.append(counts)
    if prove_monotonicity:
        assert len(checked) == 801
    return [lengths[x] for x in reps], rows


@lru_cache(None)
def kernel(dim, prove_monotonicity=False):
    lengths, rows = orbit_masses(dim, prove_monotonicity)
    # Denominators D^14 and D^28, respectively.
    return lengths, [[[sum(n**q * count for n, count in cell.items()) for cell in row]
                      for row in rows] for q in (1, 2)]
