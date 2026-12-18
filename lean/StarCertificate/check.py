"""Recompute integer prices and recover color-preserving plane motions."""

from dataclasses import dataclass
from math import isqrt
from pathlib import Path
from typing import Optional

GRID = 10**10
MIXED = [GRID, 113 * GRID // 100, 128 * GRID // 100, 145 * GRID // 100]
DIRECTIONS = ((1, 0), (-1, 0), (0, 1), (0, -1))

Point = tuple[int, int]


@dataclass(frozen=True)
class Star:
    shape: int
    horizon: int
    mask: int
    prefix: str
    receiver: int = 0

    @property
    def legs(self):
        return {p: 1 for j, p in enumerate(DIRECTIONS) if self.mask & (1 << j)}

    @property
    def distance_check(self):
        # Preserve the first three verified white tables byte for byte.
        return self.receiver == 1 or self.shape == 3

    def black(self, v):
        # In the centered chart, odd points carry the receiver color.
        return (v[0] + v[1]) % 2 == self.receiver


# The exporter orders spokes east, west, north, south. Keep the original
# opposite-pair module names so its previously checked sources stay identical.
STARS = {
    'opposite': Star(1, 7, 3, 'Star'),
    'single': Star(0, 8, 1, 'Single'),
    'adjacent': Star(2, 9, 5, 'Adjacent'),
    'black-opposite': Star(1, 9, 3, 'BlackOpposite', 1),
    'black-adjacent': Star(2, 9, 5, 'BlackAdjacent', 1),
    'black-triple': Star(3, 9, 7, 'BlackTriple', 1),
    'black-single': Star(0, 10, 1, 'BlackSingle', 1),
    'triple': Star(3, 10, 7, 'Triple'),
}


@dataclass
class Bound:
    tag: str
    upper: int
    child: int
    motion: Optional[tuple[int, int, int]] = None


@dataclass
class Node:
    ident: int
    upper: int
    depth: int
    allowance: int
    expandable: bool
    tag: str
    root: Point
    removed: set[Point]
    legs: dict[Point, int]
    inputs: list[tuple[list[Point], Bound, Optional[Bound]]]


def neighbors(v):
    return [(v[0] + dx, v[1] + dy) for dx, dy in DIRECTIONS]


def load(line, case):
    words = iter(line.split())

    def integer():
        return int(next(words))

    def point():
        # The exporter puts a white center at (1, 0). Recenter every
        # coordinate before computing fresh sites or reference motions.
        return integer() - case.receiver, integer()

    def bound():
        return Bound(next(words), integer(), integer())

    ident, upper, depth, allowance, expandable = (integer() for _ in range(5))
    tag = next(words)
    root = point()
    removed_count = integer()
    removed = {point() for _ in range(removed_count)}
    leg_count = integer()
    legs = {point(): integer() for _ in range(leg_count)}
    assert len(removed) == removed_count and len(legs) == leg_count
    assert removed.isdisjoint(legs) and all(1 <= n <= 4 for n in legs.values())
    fresh = [p for p in neighbors(root) if p not in removed]
    assert expandable in (0, 1) and depth > 0 and 0 <= allowance <= 2
    assert root in legs and root not in removed and len(fresh) <= 3
    assert case.black(root) or not any(case.black(p) for p in legs)
    assert tag in ('d', 's', 'm') and (tag == 'd') == (not fresh)
    assert tag != 's' or len(legs) == 1

    # The C++ exporter visits masks in increasing order, matrix before scalar.
    subsets = 1 << len(fresh)
    count = integer()
    assert count == subsets * (2 if tag == 'm' else 1)
    inputs = []
    for mask in range(subsets):
        selected = [p for j, p in enumerate(fresh) if mask & (1 << j)]
        inputs.append((selected, bound(), bound() if tag == 'm' else None))
    assert next(words, None) is None
    return Node(ident, upper, depth, allowance, bool(expandable), tag, root, removed, legs, inputs)


def ceildiv(n, d):
    return (n + d - 1) // d


def mul(a, b):
    return ceildiv(a * b, GRID)


def product(initial, factors):
    # Rounding at each multiplication makes the order significant.
    for value in sorted(factors):
        initial = mul(initial, value)
    return initial


def trim(removed, legs):
    return {a for a in removed if any(abs(a[0] - b[0]) + abs(a[1] - b[1]) <= 2 for b in legs)}


def motion(removed, legs, goal):
    """Try the eight square symmetries, then align the bounding boxes by translation."""
    points = set(goal.legs) | goal.removed
    goal_x = min(p[0] for p in points)
    goal_y = min(p[1] for p in points)
    for code in range(8):
        def reflect(p):
            x, y = p[::-1] if code & 1 else p
            return (-x if code & 2 else x, -y if code & 4 else y)

        start = {reflect(p) for p in (set(legs) | removed)}
        dx = goal_x - min(p[0] for p in start)
        dy = goal_y - min(p[1] for p in start)
        if (dx + dy) % 2:
            continue

        def move(p):
            x, y = reflect(p)
            return x + dx, y + dy

        if {move(p) for p in removed} == goal.removed and {move(p): n for p, n in legs.items()} == goal.legs:
            return code, dx, dy
    raise ValueError(f'No color-preserving motion to node {goal.ident}')


def star_shape(sites):
    if len(sites) == 1:
        return 0
    if len(sites) == 3:
        return 3
    assert len(sites) == 2
    x, y = sites
    return 1 if x[0] == y[0] or x[1] == y[1] else 2


def validate(src: Path, numeric: str, case: Star = STARS['opposite']) -> list[Node]:
    if not __debug__:
        raise ValueError('Run with assertions enabled.')
    black = case.black
    numbers = iter(map(int, numeric.split()))
    assert next(numbers) == GRID
    tariffs = {(b, o, c): tuple(next(numbers) for _ in range(7))
               for b in range(2) for o in range(1, 5) for c in range(5 - o)}
    stars = {(b, s): (next(numbers), next(numbers)) for b in range(2) for s in range(4)}
    assert next(numbers, None) is None

    def tariff(removed, legs, v):
        o = legs[v]
        traces = sum(p in removed for p in neighbors(v)) - o
        assert 0 < o <= o + traces <= 4
        return tariffs[black(v), o, traces]

    def star(legs):
        if not legs:
            return 0
        flags = {black(p) for p in legs}
        assert len(flags) == 1 and set(legs.values()) == {1}
        return stars[flags.pop(), star_shape(legs)][1]

    def general(removed, legs):
        if not legs:
            return 0
        count = sum(map(black, legs))
        assert count <= 3
        return product(MIXED[count], (tariff(removed, legs, v)[0] for v in legs))

    table = []

    def check_row(n):
        spectators = {p: v for p, v in n.legs.items() if p != n.root}
        fresh_count = len(n.inputs).bit_length() - 1

        def contribution(selected, bound, keep):
            removed = n.removed | {n.root}
            legs = spectators.copy() if keep else {}
            for p in selected:
                legs[p] = legs.get(p, 0) + 1
            if bound.tag == 'e':
                assert 0 < bound.child < n.ident
                child = table[bound.child - 1]
                assert child.expandable and bound.upper == child.upper and child.depth < n.depth
                assert keep or n.allowance > 0
                assert child.allowance == (2 if keep else n.allowance - 1)
                bound.motion = motion(trim(removed, legs), legs, child)
            elif bound.tag == 'r':
                assert bound.child == 0 and (not keep or not spectators) and bound.upper == star(legs)
            else:
                assert bound.child == 0 and bound.tag in ('g', 'G', 'b', 'B')
                if bound.tag.isupper():
                    removed = trim(removed, legs)
                if bound.tag.lower() == 'b':
                    assert all(black(v) for v in legs) and bound.upper == star(legs)
                else:
                    assert bound.upper == general(removed, legs)
            return ceildiv(bound.upper, 6**(fresh_count - len(selected)))

        V = U = 0
        for selected, m, s in n.inputs:
            V += contribution(selected, m, True)
            if s is not None:
                U += contribution(selected, s, False)
        _, _, detached, matrix, scalar, cross, signed = tariff(n.removed, n.legs, n.root)
        if n.tag == 'd':
            total = mul(detached, V)
        elif n.tag == 's':
            total = mul(signed, V)
        else:
            haar = product(GRID, (tariff(n.removed, n.legs, p)[1] for p in spectators))
            U = mul(haar, U)
            root = isqrt(V * U)
            total = mul(matrix, V) + mul(scalar, U) + mul(cross, root + (root * root < V * U))
        assert ceildiv(total * 100000, 99999) == n.upper

    with src.open(encoding='ascii') as rows:
        for index, line in enumerate(rows, start=1):
            try:
                node = load(line, case)
                assert node.ident == index
                check_row(node)
            except (AssertionError, StopIteration, KeyError, ValueError) as exc:
                raise ValueError(f'Invalid witness at {src}:{index}') from exc
            table.append(node)

    if not table:
        raise ValueError('Empty witness')
    root = table[-1]
    assert not root.expandable and root.removed == {(0, 0)}
    assert root.legs == case.legs and star_shape(root.legs) == case.shape
    assert root.allowance == 2 and root.depth <= case.horizon <= 10
    assert root.upper < stars[case.receiver, case.shape][0]
    return table
