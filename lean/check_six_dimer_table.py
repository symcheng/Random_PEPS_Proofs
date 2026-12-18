"""Compare the six-row Lean inputs with the manuscript calculator.

This checks the transfer of rational data. It does not establish that
the moments in the calculator are those of the Gaussian law in Lean.
"""

from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'notes' / 'theory_2026-12-03'
TABLE = HERE / 'PEPSProofs' / 'CheckerboardSixDimerTable.lean'
RADIAL = TABLE.with_name('CheckerboardSixDimerRadial.lean')


def fraction_text(q):
    return f'({q.numerator}/{q.denominator})'


def expected_row(p, b, g, center, calc):
    # Recover raw powers from the original calculator's centered powers.
    central = calc['original']['angular_central']
    moments = [central(6, 6, b, g, k) for k in range(25)]
    raw = [sum(comb(k, i) * moments[i] for i in range(k + 1)) for k in range(25)]
    full = calc['shifted_inverse'](6, 6, b, g, center, 12)
    radius = calc['fractional_radius']
    angle = full / (radius(36 * 2**g) * radius(6 * b))
    entries = ',\n    '.join(map(fraction_text, raw))
    return (f'  -- p₀ = {p}, b = {b}, gifts = {g}\n'
            f'  ⟨{fraction_text(center)}, {fraction_text(angle)}, [\n    {entries}\n  ]⟩')


def verify(source, radial_source):
    calc = run_path(str(SOURCE / 'checkerboard_shifted_angles.py'))
    rows = json.loads((SOURCE / 'checkerboard_six_three_data.json').read_text())['rows']
    centers = {}
    for row in rows:
        p = row['physical']
        if (p, row['prescribed']) not in ((3, False), (4, True)):
            raise ValueError('Unexpected sampling or prescribed-outcome parameters')
        for key, (center, order) in row['moments'].items():
            a, b, g = map(int, key.split(','))
            if a != 6:
                continue
            if order != 12 or (p, b, g) in centers:
                raise ValueError(f'Unexpected degree or duplicate row for {key}')
            centers[p, b, g] = Fraction(center, 100)

    keys = [(p, p * 6**j, g) for p, j, g in product((3, 4), range(1, 4), range(3))]
    if set(centers) != set(keys):
        raise ValueError('Missing or extra six-row cases')
    shapes = {n for _, b, g in keys for n in (36 * 2**g, 6 * b)}
    prices = []
    for n in sorted(shapes):
        scaled = calc['fractional_radius'](n) * 10**12
        if scaled.denominator != 1:
            raise ValueError(f'Unexpected rounding for shape {n}')
        prices.append(f'  | {n} => {scaled} / 10^12')
    prefix = 'def sixDimerRadiusQ : ℕ → ℚ\n'
    if radial_source.split(prefix, 1)[1].split('\n  | _ => 0\n', 1)[0] != '\n'.join(prices):
        raise ValueError('Lean radial table mismatch')
    start = 'private def sixDimerRows : Array SixDimerRow := #[\n'
    data = source.split(start, 1)[1].split('\n  ]\n', 1)[0]
    entries = data.split('⟩,\n')
    if len(entries) != len(keys):
        raise ValueError('Incorrect Lean row count')
    for i, key in enumerate(keys):
        actual = entries[i] + ('⟩' if i + 1 < len(keys) else '')
        if actual != expected_row(*key, centers[key], calc):
            raise ValueError(f'Lean data mismatch at (physical, columns, gifts) = {key}')


if __name__ == '__main__':
    verify(TABLE.read_text(), RADIAL.read_text())
    print('Matched 18 centers, 450 ordinary moment entries, 18 angular targets and 8 radii.')
