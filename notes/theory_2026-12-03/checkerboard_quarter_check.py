"""Verify the three-row Markov counting law and the quarter-sublattice Born bound."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
fourth = run_path(str(HERE / 'checkerboard_fourth_check.py'))
shape = fourth['shape']
SCALE = shape['scale']
BITS = tuple(product((0, 1), repeat=3))


@lru_cache(None)
def compatible(column):
    return tuple(i for i, v in enumerate(BITS)
                 if all(a == 2 or a == b for a, b in zip(column, v)))


@lru_cache(None)
def column_log(kernel, left, middle, right):
    """Lower log of the conditional third-column probability for any earlier history."""
    a, b, c = map(compatible, (left, middle, right))
    if len(c) == len(BITS):
        return Q(0)
    second = {j: Q(sum(kernel[j][k] for k in c), sum(kernel[j])) for j in b}
    value = min(sum(kernel[i][j] * second[j] for j in b) /
                sum(kernel[i][j] for j in b) for i in a)
    lower = Q(value.numerator * SCALE // value.denominator, SCALE)
    assert 0 < lower <= value <= 1
    return shape['lowlog'](lower)


@lru_cache(None)
def strip_log(kernel, w):
    rotations = {u for u, _, _ in shape['faces'](w, 0, 0)}
    total = Q(0)
    for u in rotations:
        columns = [tuple(u[j + 3 * i] for i in range(3)) for j in range(3)]
        total += column_log(kernel, *columns)
    return total / (3 * len(rotations))


def window_columns(row):
    old = dict(row, laws={k: v for k, v in row['laws'].items() if v[0] != 'markov'})
    extra = {k: tuple(map(tuple, law[1])) for k, law in row['laws'].items()
             if law[0] == 'markov'}
    assert all(len(q) == 8 and all(len(r) == 8 and min(r) > 0 for r in q) for q in extra.values())
    for label, features, cost in shape['window_columns'](old):
        features.update({key: strip_log(kernel, label[1]) for key, kernel in extra.items()})
        yield label, features, cost


def verify(row):
    assert row['profile'] == 'quarter' and row['D'] == 7 and row['direct']
    dual = {k: Q(v, SCALE) for k, v in row['dual'].items()}
    assert all(v >= 0 for k, v in dual.items()
               if k in ('euler', 'outer', 'perimeter') or k.startswith('deg') or k in row['laws'])
    assert sum(dual.get(k, 0) for k in row['laws']) == 1
    allowance = Q(1, 10**6)
    for generate in (fourth['spin_columns'], fourth['operation_columns'], window_columns):
        for name, features, cost in generate(row):
            assert cost <= sum(dual.get(k, 0) * v for k, v in features.items()) + allowance, name
    assert dual['area'] + 31 * allowance + shape['log_up'](Q(row['base'], 1000), -1) < 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to verify the certificate.')
    for entry in run_path(str(HERE / 'checkerboard_quarter_data.py'))['ROWS']:
        verify(entry)
        print(f"D={entry['D']}: quarter sublattice, Born, 148 spin orbits, "
              f"975 colored windows, base {entry['base']}/1000.")
