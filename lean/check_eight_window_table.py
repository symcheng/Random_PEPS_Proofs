"""Compare the binary D=8 strip and logarithm tables against their source data.

This small transfer check does not run the window enumeration or the Lean audits.
"""

import ast
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'notes' / 'theory_2026-12-03' / 'checkerboard_eight_data.py'
DATA = HERE / 'PEPSProofs' / 'CheckerboardEightWindowData.lean'
LOGS = DATA.with_name('CheckerboardEightWindowLogs.lean')


def strip_tables():
    assignment, = [node for node in ast.parse(SOURCE.read_text()).body
                   if isinstance(node, ast.Assign) and node.targets[0].id == 'ROWS']
    row = ast.literal_eval(assignment.value)[0]
    if (row['D'], row['profile'], row['direct']) != (8, 'checker', True):
        raise ValueError('Expected the direct D=8 checkerboard row')
    tables = [Counter(), Counter()]
    for key, value in row['dual'].items():
        if not key.startswith('shift'):
            continue
        match = re.fullmatch(r'shift([01])([01])([01])-([012]{6})', key)
        if not match:
            raise ValueError(f'Unexpected strip key {key}')
        axis, y, x, word = match.groups()
        if axis == '1':
            # Transpose the 2 × 3 rectangle to the 3 × 2 layout before summing.
            word = ''.join(word[i] for i in (0, 3, 1, 4, 2, 5))
        tables[int(y != x)][int(word, 3)] += value
    return [sorted((k, v) for k, v in t.items() if v) for t in tables]


def log_bounds(x):
    """The 16 terms and geometric remainder in readoutEightLogUnitUpper."""
    y = (x - 1) / (x + 1)
    lower = 2 * sum(y**i / i for i in range(1, 32, 2))
    return lower, lower + 2 * y**33 / (1 - y*y)


def check_logs():
    text = LOGS.read_text()
    # Only integer, addition, multiplication and division occur in argument.
    ops = {ast.Add: Fraction.__add__, ast.Mult: Fraction.__mul__, ast.Div: Fraction.__truediv__}

    def rational(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Fraction(node.value)
        if isinstance(node, ast.BinOp) and type(node.op) in ops:
            return ops[type(node.op)](rational(node.left), rational(node.right))
        raise ValueError('Unexpected rational expression in argument')

    args = text.split('def argument ', 1)[1].split('![', 1)[1].split(']', 1)[0]
    xs = [rational(node) for node in ast.parse(f'[{args}]', mode='eval').body.elts]
    rows = re.findall(r'⟨(-?\d+), (-?\d+), (-?\d+)⟩', text)
    if len(xs) != 12 or len(rows) != len(xs):
        raise ValueError('Expected twelve logarithm arguments and witnesses')
    for i, (x, row) in enumerate(zip(xs, rows)):
        shift, lower, upper = map(int, row)
        u = x / Fraction(2)**shift
        if not 1 <= u <= 2:
            raise ValueError(f'Bad binary shift at log index {i}')
        a, b = log_bounds(u)
        lo, hi = sorted(shift * v for v in log_bounds(Fraction(2)))
        if not lower <= 10**10 * (a + lo) <= 10**10 * (b + hi) <= upper:
            raise ValueError(f'Bad interval at log index {i}')


def main():
    data = DATA.read_text()
    tables = strip_tables()
    for c, table in enumerate(tables):
        body = data.split(f'def potential{c} : ℕ → ℤ\n', 1)[1].split('  | _ => 0\n', 1)[0]
        expected = ''.join(f'  | {key} => {value}\n' for key, value in table)
        if body != expected:
            raise ValueError(f'Strip table mismatch for color {c}')
    check_logs()
    print(f'Matched {len(tables[0])} + {len(tables[1])} strip coefficients and 12 log intervals.')


if __name__ == '__main__':
    main()
