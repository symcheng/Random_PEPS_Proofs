"""Build rational local tariffs and verify the ten-step bond-six star certificate."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import argparse
import os
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
COMMON = run_path(str(HERE / 'block_checker_large_frontier_check.py'))
ROOT = COMMON['root']
TYPES = COMMON['TYPES']
SCALE = 10**10
LAMBDA = F(995,1000)
MIXED = [F(1), F(113,100), F(128,100), F(145,100)]
VECTORS = [[771, 1072, 1214, 806], [424, 1402, 1424, 1460]]


def ceil_grid(x):
    return -((-x.numerator * SCALE) // x.denominator)


def floor_grid(x):
    return x.numerator * SCALE // x.denominator


def star(q, shape):
    size = [1, 2, 2, 3][shape]
    return F(VECTORS[q][shape], 20_000) * COMMON['w'](0,q,1,0)**size


def local_rows():
    rows = {}
    for q in (0,1):
        for o,c in TYPES:
            k = (2-q)*6**(o+c)
            weight, beta = COMMON['w'](0,q,o,c), COMMON['beta'](q,o,c)
            detached = beta*(1-F(1,k))
            matrix, scalar = COMMON['charges'](q,o,c)
            if (q,o,c) == (1,1,0):
                # Rounded outwards from the joint inverse estimate.
                matrix, scalar = F(1076,1000), F(210,1000)
            cross = min(2*ROOT(matrix*scalar), F(15,2*k)*matrix)
            signed = matrix*(1+F(3,k+1))+scalar*(1-F(1,k))
            if (o,c) == (1,0):
                signed = F(291,250) if q else F(931,1287)
            # Each component is now a deliberately chosen rational upper tariff.
            vals = [weight, beta, detached, matrix, scalar, cross, signed]
            rows[q,o,c] = [F(ceil_grid(z),SCALE) for z in vals]
    return rows


def verify_rows(rows):
    # An eligible but still unmeasured black site has the ordinary two-row law.
    for o,c in TYPES:
        assert all(rows[0,o,c][j] <= rows[1,o,c][j] for j in range(1,7))
    # This domination permits erasing deleted vertices more than two steps
    # from the currently selected endpoints.
    for (q,o,c), row in rows.items():
        weight, beta, detached, matrix, scalar, cross, signed = row
        for lesser in range(c):
            prior = rows[q,o,lesser]
            factor = 6**(c-lesser)
            assert weight <= prior[0] and beta <= prior[1]
            if o+c < 4:
                assert all(row[j]*factor <= prior[j] for j in (3,4,5,6))
            else:
                assert detached*factor <= prior[3]
    # At a black-priority intermediate state, every black endpoint has one
    # selected leg, there are at most three such endpoints, and none can
    # be born when deleting another black endpoint.
    w = lambda q,s,c: F(1) if s==0 else rows[q,s,c][0]
    rb = max(rows[1,1,c][1] / w(1,1,c) for c in range(4))
    assert all(rows[0,o,c][1] <= w(0,o,c) for o,c in TYPES)
    h = max((w(0,s,t+1)/6+w(0,s+1,t))/w(0,s,t)
            for s in range(4) for t in range(4-s))
    for b in range(1,4):
        for c in range(4):
            wx, _, detached, matrix, scalar, cross, _ = rows[1,1,c]
            i = 3-c
            if i == 0:
                assert detached*MIXED[b-1]/wx <= LAMBDA*MIXED[b]
                continue
            signal = sum(F(1,6**(i-bin(mask).count('1')))*
                         max(star(0,shape) for shape,arity in enumerate((1,2,2,3))
                             if arity==bin(mask).count('1')) for mask in range(1,1<<i))
            v = h**i * MIXED[b-1]/wx
            u = rb**(b-1)*signal/wx
            assert matrix*v+scalar*u+cross*ROOT(v*u) <= LAMBDA*MIXED[b]
    assert max(F(a,20_000) for row in VECTORS for a in row) == F(73,1000)


def input_table(rows):
    lines = [str(SCALE)]
    for q in (0,1):
        for o,c in TYPES:
            lines.append(' '.join(str(int(z*SCALE)) for z in rows[q,o,c]))
    for q in (0,1):
        for shape in range(4):
            lines.append(f'{floor_grid(star(q,shape))} {ceil_grid(star(q,shape))}')
    return '\n'.join(lines)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows-only', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    rows = local_rows()
    verify_rows(rows)
    if args.rows_only:
        print('Local deletion comparisons and the four mixed terminal factors passed.')
        return
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / 'check_stars'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O3',
                        str(HERE/'checkerboard_six_star_check.cpp'), '-o', str(executable)], check=True)
        subprocess.run([str(executable)], input=input_table(rows), text=True, check=True)


if __name__ == '__main__':
    main()
