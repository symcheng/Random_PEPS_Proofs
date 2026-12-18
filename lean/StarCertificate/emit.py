"""Emit Lean data and kernel checks for the isolated stars from the integer rows."""

import argparse
from pathlib import Path
from runpy import run_path

from check import STARS, Star, validate

NS = 'PEPSProofs.ReadoutBorn.CheckerboardStar'
BLOCK_SIZE = 32
GROUP_SIZE = 8
BOUND_TAGS = {
    'g': '.generalStop false', 'G': '.generalStop true',
    'b': '.blackStarStop false', 'B': '.blackStarStop true', 'r': '.starRestart',
}
DELETION_TAGS = {'d': '.detached', 's': '.signed', 'm': '.mixed'}


def input_table() -> str:
    """Recreate the C++ input from the manuscript's rational tariff calculation."""
    if not __debug__:
        raise ValueError('Run with assertions enabled.')
    notes = Path(__file__).resolve().parents[2] / 'notes/theory_2026-12-03'
    checker = run_path(str(notes / 'checkerboard_six_star_check.py'))
    rows = checker['local_rows']()
    checker['verify_rows'](rows)
    return checker['input_table'](rows)


def points(xs):
    return ', '.join(f'({x},{y})' for x, y in xs)


def finset(xs):
    return '{' + points(xs) + '}' if xs else '∅'


def cut(row):
    legs = [p for p, count in row.legs.items() for _ in range(count)]
    return f'⟨{finset(sorted(row.removed))}, ↑([{points(legs)}] : List StarPoint)⟩'


def bound_source(bound):
    if bound is None:
        return '.starRestart'
    if bound.tag != 'e':
        return BOUND_TAGS[bound.tag]
    code, dx, dy = bound.motion
    flags = ', '.join('true' if code & bit else 'false' for bit in (1, 2, 4))
    return f'.reference {bound.child} ⟨{flags}, ({dx},{dy})⟩'


def node_source(row):
    records = [f'    ⟨{finset(selected)}, {bound_source(m)}, {bound_source(s)}⟩'
               for selected, m, s in row.inputs]
    return (f'private def node{row.ident} : PlanarWitnessNode :=\n'
            f'  ⟨⟨{cut(row)}, {row.upper}, {row.depth}, {row.allowance}⟩, '
            f'{points([row.root])}, {DELETION_TAGS[row.tag]}, [\n' +
            ',\n'.join(records) + '\n  ]⟩\n')


def write_module(dst, name, imports, body):
    lines = [f'import {module}' for module in imports]
    lines.extend(['', f'namespace {NS}', '', *body, '', f'end {NS}', ''])
    (dst / f'{name}.lean').write_text('\n'.join(lines), encoding='utf-8')


def lean_names(case):
    # starPlanarBlack is indexed by the center, opposite to the receivers.
    module = case.prefix
    return module, module[0].lower() + module[1:], 'false' if case.receiver else 'true'


def write_group(dst, group, blocks, case):
    module, symbol, center = lean_names(case)
    if case.distance_check:
        checker = 'FastReference'
        reduction = [
            '  simp only [← PlanarWitnessTable.checkBlockCached_eq, PlanarWitnessTable.checkBlockCached,',
            '    PlanarWitnessNode.checkCached, PlanarWitnessNode.checkInputsCached, ← PlanarWitnessNode.checkChildDistance_eq]',
        ]
    else:
        checker = 'FastWitnessScratch'
        reduction = ['  rw [← PlanarWitnessTable.checkBlockCached_eq]']
    first = group * GROUP_SIZE
    last = min(first + GROUP_SIZE, len(blocks))
    data = []
    proofs = []
    for i in range(first, last):
        data.extend(node_source(row) for row in blocks[i])
        names = ', '.join(f'node{row.ident}' for row in blocks[i])
        data.extend([f'def {symbol}WitnessBlock{i} : Array PlanarWitnessNode := #[{names}]', ''])
        proofs.extend([
            'set_option maxHeartbeats 2000000 in',
            'set_option maxRecDepth 20000 in',
            f'theorem {symbol}WitnessBlock{i}_checked :',
            f'    {symbol}WitnessTable.checkBlock (starPlanarBlack {center}) {i} = true := by',
            *reduction,
            '  decide +kernel', '',
        ])
    proofs.extend([
        f'theorem {symbol}WitnessGroup{group}_checked (i : ℕ) (lo : {first} ≤ i) (hi : i < {last}) :',
        f'    {symbol}WitnessTable.checkBlock (starPlanarBlack {center}) i = true := by',
        '  interval_cases i',
    ])
    proofs.extend(f'  · exact {symbol}WitnessBlock{i}_checked' for i in range(first, last))
    if last == len(blocks):
        data.append(f'def {symbol}WitnessRoot : PlanarWitnessNode := node{blocks[-1][-1].ident}')
    else:
        data.pop()
    write_module(dst, f'{module}WitnessData{group:03}', ['PEPSProofs.CheckerboardStarPlanarWitnessTable'], data)
    write_module(dst, f'{module}WitnessProof{group:03}', [f'{module}WitnessTable', checker], proofs)


def group_range(symbol, lo, hi, margin='  '):
    """Split the range of block indices into a balanced tree of group proofs."""
    if hi - lo == 1:
        return [f'{margin}exact {symbol}WitnessGroup{lo}_checked i (by omega) (by omega)']
    mid = (lo + hi) // 2
    return [f'{margin}by_cases cut{mid} : i < {mid * GROUP_SIZE}',
            f'{margin}·', *group_range(symbol, lo, mid, margin + '  '),
            f'{margin}·', *group_range(symbol, mid, hi, margin + '  ')]


def export(rows, dst, case: Star = STARS['opposite']):
    module, symbol, center = lean_names(case)
    table = validate(rows, input_table(), case)
    blocks = [table[i:i + BLOCK_SIZE] for i in range(0, len(table), BLOCK_SIZE)]
    groups = range((len(blocks) + GROUP_SIZE - 1) // GROUP_SIZE)
    dst.mkdir(parents=True, exist_ok=True)
    for group in groups:
        write_group(dst, group, blocks, case)

    write_module(dst, f'{module}WitnessTable', [f'{module}WitnessData{i:03}' for i in groups], [
        f'def {symbol}WitnessTable : PlanarWitnessTable :=',
        f'  ⟨{BLOCK_SIZE}, #[',
        ',\n'.join(f'    {symbol}WitnessBlock{i}' for i in range(len(blocks))),
        '  ]⟩',
    ])
    root = table[-1]
    write_module(dst, f'{module}WitnessChecked', [f'{module}WitnessProof{i:03}' for i in groups], [
        f'theorem {symbol}WitnessTable_checked (i : ℕ) (hi : i < {symbol}WitnessTable.blocks.size) :',
        f'    {symbol}WitnessTable.checkBlock (starPlanarBlack {center}) i = true := by',
        f'  change i < {len(blocks)} at hi',
        *group_range(symbol, 0, len(groups)),
        '', '/-- The checked row covers the concrete initial star. -/',
        f'theorem {symbol}WitnessTable_root :',
        f'    ∃ node, {symbol}WitnessTable.node? {root.ident} = some node ∧',
        f'      node.check (starPlanarBlack {center}) {symbol}WitnessTable.lookup = true ∧',
        f'      node.header.depth = {root.depth} ∧ node.header.upper = {root.upper} ∧',
        f'      node.header.cut = {cut(root)} := by',
        f'  refine ⟨{symbol}WitnessRoot, rfl, ?_, rfl, rfl, rfl⟩',
        f'  exact {symbol}WitnessTable.checked_of_node _ {symbol}WitnessTable_checked (index := {root.ident}) rfl',
    ])
    print(f'Exported {len(table)} rows as {len(blocks)} blocks in {len(groups)} groups.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rows', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--case', choices=STARS, default='opposite')
    args = parser.parse_args()
    export(args.rows, args.destination, STARS[args.case])


if __name__ == '__main__':
    main()
