"""Exact paired-bond and no-leaf certificate for the prescribed quarter sublattice."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
quarter = run_path(str(HERE / 'checkerboard_quarter_check.py'))
shape = quarter['shape']
fourth = quarter['fourth']
kernel = run_path(str(HERE / 'checkerboard_mask_kernel.py'))['kernel']
SCALE = shape['scale']


def spin_columns(row):
    d = row['D']
    lengths, kernels = kernel(d)
    msg, = row['g']
    assert len(msg) == 148 and all(0 < m <= SCALE and m * d**(s-2) >= SCALE for m, s in zip(msg, lengths))
    for c, degree in product(range(2), range(1, 5)):
        for i in range(1, min(degree, 2) + 1):
            coeff = [(1 + c)**(7-s) * m**(degree-i) * d**((7-s)*(4-degree))
                     for s, m in zip(lengths, msg)]
            factor = Q(SCALE)**(2*i-degree) / ((1+c)**7 * d**(5*(4-degree) + 14*i))
            upper = max(factor * sum(a*b for a, b in zip(line, coeff)) / m**i
                        for line, m in zip(kernels[i-1], msg))
            yield ('spin', c, degree, i), {f'sp{c}{degree}': 1, 'one': int(i == 1)}, shape['log_up'](shape['near_upper'](upper), Q(1, 4))


def window_columns(row):
    for label, f, _ in quarter['window_columns'](row):
        w = label[1]
        boundary = int(w[4] == 0) * sum(w[k] == 1 for k in shape['neighbors'])
        yield label, f, shape['log_up'](Q(row['D']), -Q(boundary, 2))


def verify(row):
    assert row['D'] == 7 and row['profile'] == 'quarter' and not row['direct']
    dual = {k: Q(v, SCALE) for k, v in row['dual'].items()}
    assert all(v >= 0 for k, v in dual.items()
               if k in ('euler', 'outer', 'perimeter') or k.startswith('deg') or k in row['laws'])
    assert sum(dual.get(k, 0) for k in row['laws']) == 1
    eps = Q(1, 10**6)
    for generator in (spin_columns, fourth['operation_columns'], window_columns):
        for name, f, cost in generator(row):
            assert cost <= sum(dual.get(k, 0) * v for k, v in f.items()) + eps, name
    assert dual['area'] + 31 * eps + shape['log_up'](Q(row['base'], 1000), -1) < 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to verify the certificate.')
    for row in run_path(str(HERE / 'checkerboard_quarter_fixed_data.py'))['ROWS']:
        verify(row)
        print(f"D=7: prescribed quarter sublattice, 37577 states, 16 pair masks, "
              f"148 orbits, 975 colored windows, base {row['base']}/1000.")
