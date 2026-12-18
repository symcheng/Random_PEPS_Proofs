"""Verify isolated-star certificates in Lean or independently check integer prices."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
from itertools import groupby
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent

# Load the same local scripts for command-line runs and unittest imports.
_import_path = sys.path.copy()
try:
    sys.path[:0] = [str(HERE), str(PROJECT)]
    import check_coverage
    from check import STARS, validate
    from emit import export, input_table
finally:
    sys.path[:] = _import_path
    del _import_path

DIGESTS = {
    'opposite': (290, '302bc8936308fa2f18f22b4879557e574fde487a6537595368d6a48f03322193'),
    'single': (58, '67eed5ff51ea51672664e55cfb7883a835a10015e73fb9455510a8092a955496'),
    'adjacent': (96, '166c9791d0b3a4dbc9042947a960447a24e7d86260da5d8c689413265a58b8e1'),
    'black-opposite': (156, 'ccdc51139848b4b47b2387926c7eed385a19cf72be58f41660db55aaff4af9ef'),
    'black-adjacent': (168, 'c42e0439aed3d364b8769a65ff8c6efac866be0b019fccbf7c9b3fdf6d57bd38'),
    'black-triple': (234, 'ec45f3913761af609ffd303737855813f3cc2fa40f1fd16a14ac65b291bc9e65'),
    'black-single': (318, 'd18f8dc11642b5d7f4b59095769411971a365bfa908a1805dbf0d770e197cb35'),
    'triple': (354, '917cb5d4d6cbadd588a0a04951060d07692f8a9d3de005763bdff0f3d70ecd4f'),
}
SAMPLING = ('SixWithOpposite', 'SixWithWhitePairs', 'SixWithBlackPairs',
            'SixWithBlackTriple', 'SixVerified', 'ScaledVerified', 'CombinedRanges')

STAR_IMPORTS = ('CheckerboardStarTariffs', 'CheckerboardStarPlanarWitnessTable',
                'CheckerboardStarTorusWitnessEntry')
SAMPLING_IMPORTS = {
    'SixWithOpposite': ('CheckerboardSixSampling',),
    'ScaledVerified': ('CheckerboardScaledTorus',),
    'CombinedRanges': ('CheckerboardDirectSampling',),
    'ThroughEight': ('CheckerboardEightVerified',),
    'ThroughSeven': ('CheckerboardSevenRouteJoint', 'CheckerboardSevenSpinGenerated.Checked',
                     'CheckerboardSevenPolygonCertificate', 'CheckerboardJointComplexity'),
}


def project_targets(names):
    imports = list(STAR_IMPORTS)
    for module, targets in SAMPLING_IMPORTS.items():
        if module in names:
            imports.extend(targets)
    return tuple('PEPSProofs.' + target for target in imports)


THROUGH_SEVEN_TARGETS = project_targets(SAMPLING_IMPORTS)


def witness_module(name):
    case = STARS[name]
    return case.prefix if case.receiver else 'White' + name.capitalize()


def generate_table(work, binary, name, case, numeric, integers_only):
    rows = work / f'{name}.rows'
    with rows.open('wb') as stream:
        subprocess.run([binary, str(case.horizon), str(case.receiver), str(case.mask)],
                       input=numeric.encode('ascii'), stdout=stream, check=True)
    if integers_only:
        table = validate(rows, numeric, case)
        print(f'Integer check only: {name}, {len(table)} nodes, root {table[-1].upper}', flush=True)
        return
    export(rows, work, case)
    files = sorted(work.glob(f'{case.prefix}Witness*.lean'))
    digest = hashlib.sha256()
    for path in files:
        digest.update(path.read_bytes())
    if (len(files), digest.hexdigest()) != DIGESTS[name]:
        raise RuntimeError(f'Unexpected {name} sources: {len(files)} files, {digest.hexdigest()}')
    print(f'Matched {name}: {len(files)} source files, SHA-256 {digest.hexdigest()}', flush=True)


def generate(work, with_sampling=False, case='opposite', integers_only=False, *,
             through_eight=False, through_seven=False):
    binary = work / 'export'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                    HERE / 'export.cpp', '-o', binary], check=True)
    numeric = input_table()
    selected = list(STARS) if case == 'all' else [case]
    for name in selected:
        generate_table(work, binary, name, STARS[name], numeric, integers_only)
    if integers_only:
        return
    names = ['FastTariffScratch', 'FastWitnessScratch']
    if any(STARS[name].distance_check for name in selected):
        names.append('FastReference')
    if case != 'opposite':
        names.append('StarRoot')
    names.extend(map(witness_module, selected))
    if with_sampling:
        names.extend(SAMPLING if case == 'all' else SAMPLING[:1])
    if through_eight or through_seven:
        names.append('ThroughEight')
    if through_seven:
        names.append('ThroughSeven')
    for name in names:
        shutil.copyfile(HERE / f'{name}.lean', work / f'{name}.lean')
    return names


def build_order(work):
    names = ['FastTariffScratch', 'FastWitnessScratch']
    for helper in ('FastReference', 'StarRoot'):
        if (work / f'{helper}.lean').is_file():
            names.append(helper)
    for name, case in STARS.items():
        entry = witness_module(name)
        if not (work / f'{entry}.lean').is_file():
            continue
        prefix = case.prefix + 'Witness'
        names += [p.stem for p in sorted(work.glob(prefix + 'Data*.lean'))]
        names.append(prefix + 'Table')
        names += [p.stem for p in sorted(work.glob(prefix + 'Proof*.lean'))]
        names += [prefix + 'Checked', entry]
    for name in (*SAMPLING, 'ThroughEight', 'ThroughSeven'):
        if (work / f'{name}.lean').is_file():
            names.append(name)
    if len(names) != len(set(names)) or set(names) != {p.stem for p in work.glob('*.lean')}:
        raise RuntimeError('Lean build order does not cover all certificate sources exactly once')
    return names


def compile_modules(names, compile_one, jobs):
    """Parallelize only sibling chunks from emit.write_group, preserving import barriers."""
    if jobs < 1:
        raise ValueError('jobs must be positive')
    if jobs == 1:
        for item in enumerate(names, 1):
            compile_one(item)
        return

    def batch(item):
        name = item[1]
        match = re.fullmatch(r'(\w+Witness(?:Data|Proof))\d+', name)
        return match[1] if match else name

    # A table imports every data chunk. Its checked theorem imports every proof
    # chunk. Wait for all sibling processes before running either importer.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _, items in groupby(enumerate(names, 1), key=batch):
            futures = [pool.submit(compile_one, item) for item in items]
            try:
                for done in as_completed(futures):
                    done.result()
            except BaseException:
                for task in futures:
                    task.cancel()
                raise


def verify(work, *, no_lean_memory_limit=False, audit_coverage=False, jobs=1):
    # Lake can supply relative search paths. Resolve them before switching directories.
    work = work.resolve()
    paths = [Path(p).resolve() for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    names = build_order(work)
    targets = project_targets(names)
    if audit_coverage:
        if len(names) != 1695 or names[-1] != 'ThroughSeven' or targets != THROUGH_SEVEN_TARGETS:
            raise RuntimeError('Coverage requires the full 1695-module ThroughSeven build.')
        # The project objects checked by Lake must also be the ones imported by Lean.
        root = next((p for p in paths if (p / 'PEPSProofs').is_dir()), None)
        if root != (PROJECT / '.lake/build/lib/lean').resolve():
            raise RuntimeError('Unexpected PEPSProofs search path. Run with lake env in this project.')
        paths_to_check = [root]
        targets = (*check_coverage.BASELINE_TARGETS, *targets)
    else:
        paths_to_check = paths
    for target in targets:
        obj = Path(*target.split('.')).with_suffix('.olean')
        if not any((p / obj).is_file() for p in paths_to_check):
            raise RuntimeError(f'Missing {target}. Build the prerequisites and use lake env as in README.md.')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
    memory = [] if no_lean_memory_limit else ['-M', '16384']

    def compile_one(item):
        i, name = item
        print(f'[{i}/{len(names)}] {name}', flush=True)
        # The final block-index reduction unfolds the full table.
        subprocess.run(['lean', '-j', '2', *memory, '-s', '65536',
                        '-DwarningAsError=true', '-DrelaxedAutoImplicit=false',
                        '-DmaxRecDepth=20000', '-DmaxHeartbeats=4000000',
                        '-o', f'{name}.olean', f'{name}.lean'],
                       cwd=work, env=env, check=True)
        if audit_coverage and not (work / f'{name}.olean').is_file():
            raise RuntimeError(f'Missing fresh certificate object: {name}.olean')
    compile_modules(names, compile_one, jobs)
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=[*STARS, 'all'],
                        help='check one witness or all available witnesses')
    parser.add_argument('--integers-only', action='store_true',
                        help='independently reprice the tables (default: all eight), without Lean')
    parser.add_argument('--with-sampling', action='store_true',
                        help='apply the default or combined witnesses to the D=6 theorem for p >= 2')
    parser.add_argument('--through-eight', action='store_true',
                        help='combine all star witnesses with binary D >= 8 (implies --case all --with-sampling)')
    parser.add_argument('--through-seven', action='store_true',
                        help='include binary D = 7 with checked spin and directional polygon certificates')
    parser.add_argument('--audit-coverage', action='store_true',
                        help='audit manuscript coverage in the same --through-seven Lean run')
    parser.add_argument('--no-lean-memory-limit', action='store_true',
                        help='omit the per-process Lean memory limit on a compute server')
    parser.add_argument('--jobs', type=int, default=1,
                        help='maximum simultaneous Lean processes for independent chunks (default: 1)')
    parser.add_argument('--emit-only', type=Path, metavar='NEW_DIR',
                        help='recreate the sources in a new directory, without checking them in Lean')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive.')
    if args.audit_coverage and (not args.through_seven or args.integers_only or args.emit_only):
        parser.error('--audit-coverage requires --through-seven without --integers-only or --emit-only.')
    if args.through_eight or args.through_seven:
        if args.case not in (None, 'all'):
            parser.error('Both combined ranges require all eight star witnesses.')
        args.case = 'all'
        args.with_sampling = True
    if args.integers_only and (args.with_sampling or args.emit_only):
        parser.error('--integers-only cannot emit Lean proofs or apply the sampling theorem.')
    if args.case is None:
        args.case = 'all' if args.integers_only else 'opposite'
    if args.with_sampling and args.case not in ('opposite', 'all'):
        parser.error('The sampling proofs import WhiteOpposite. Use --case all to include the new witnesses.')
    if args.emit_only:
        work = args.emit_only.resolve()
        work.mkdir(parents=True, exist_ok=False)
        generate(work, args.with_sampling, args.case, through_eight=args.through_eight,
                 through_seven=args.through_seven)
        return
    if args.audit_coverage:
        check_coverage.check_prerequisites(THROUGH_SEVEN_TARGETS)
    cache = PROJECT / '.lake'
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache, prefix='star-') as folder:
        work = Path(folder)
        copied = generate(work, args.with_sampling, args.case, args.integers_only,
                          through_eight=args.through_eight, through_seven=args.through_seven)
        if args.integers_only:
            return
        env = verify(work, no_lean_memory_limit=args.no_lean_memory_limit,
                     audit_coverage=args.audit_coverage, jobs=args.jobs)
        if args.audit_coverage:
            result = check_coverage.audit(no_lean_memory_limit=args.no_lean_memory_limit,
                                          certificate_env=env)
            # Lake tracks project dependencies, but the copied sources live outside its build.
            check_coverage.check_prerequisites(THROUGH_SEVEN_TARGETS)
            for name in copied:
                source = HERE / f'{name}.lean'
                if source.read_bytes() != (work / source.name).read_bytes():
                    raise RuntimeError(f'Certificate source changed during verification: {source}')
            check_coverage.print_report(*result)
        if args.through_seven:
            print('Passed checkerboard_joint_all_parameters and checkerboard_joint_paper '
                  'with their axiom audits.', flush=True)


if __name__ == '__main__':
    main()
