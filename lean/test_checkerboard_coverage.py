"""Exercise the coverage gate without generating tables or running Lean or Lake."""

from contextlib import ExitStack, redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from threading import Barrier
import unittest
from unittest.mock import patch

if __package__:
    from .StarCertificate import verify
else:
    from StarCertificate import verify

coverage = verify.check_coverage
JOINT = ('--through-seven', '--audit-coverage')
FRESH = ['lake', '--no-build', 'build', *coverage.BASELINE_TARGETS, *verify.THROUGH_SEVEN_TARGETS]
SUCCESS = subprocess.CompletedProcess([], 0, 'Checked 105 distinct checkerboard paper instances\n'
                                              'Checked appendix reuse: two full theorems and two sampling clauses\n'
                                              'Coverage audit passed\n')


class CoverageTest(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        use = stack.enter_context
        self.out = use(redirect_stdout(StringIO()))
        project = Path(use(tempfile.TemporaryDirectory())).resolve()
        self.root = project / '.lake/build/lib/lean'
        (self.root / 'PEPSProofs').mkdir(parents=True)
        use(patch.object(verify, 'PROJECT', project))
        use(patch.dict(os.environ, LEAN_PATH=os.path.relpath(self.root)))
        sources = ['FastTariffScratch', 'FastWitnessScratch', 'FastReference', 'StarRoot',
                   *map(verify.witness_module, verify.STARS), *verify.SAMPLING, 'ThroughEight', 'ThroughSeven']
        self.copies = {p.name: p.read_bytes() for p in verify.HERE.glob('*.lean')}
        self.generate = use(patch.object(verify, 'generate', return_value=sources))
        read_bytes = Path.read_bytes
        use(patch.object(Path, 'read_bytes', lambda p: read_bytes(p) if p.parent == verify.HERE
                         else self.copies[p.name]))
        total = sum(n for n, _ in verify.DIGESTS.values())
        self.modules = [f'Witness{i}' for i in range(total)] + sources
        use(patch.object(verify, 'build_order', return_value=self.modules))
        use(patch.object(Path, 'is_file', return_value=True))
        self.run = use(patch.object(subprocess, 'run', return_value=SUCCESS))

    def invoke(self, *args):
        with patch.object(sys, 'argv', ['verify.py', *args]):
            verify.main()

    def test_paper_instances(self):
        expected = {(d, p) for d, top in [(6, 69), (7, 22), (8, 11), (9, 6), (10, 4), (11, 3)]
                    for p in range(3, top + 1)} | {(7, 2), (8, 2)}
        self.assertEqual(len(expected), 105)
        self.assertCountEqual(coverage.parameter_cases(), expected)
        source = coverage.parameter_audit()
        for d, p in expected:
            self.assertIn(f'theorem case_{d}_{p} : AppendixReuse.Sampling {d} {p} (by decide) :=\n'
                          f'  checkerboard_joint_paper {d} {p} (by decide) (by decide)', source)
        self.assertCountEqual(re.findall(r'``case_(\d+_\d+)', source),
                              [f'{d}_{p}' for d, p in expected])
        self.assertIn('map CheckerboardProfile.rows', source)
        self.assertIn('Lean.collectAxioms name', source)
        self.assertIn('contains ``checkerboard_joint_paper', source)
        with patch.object(coverage, 'parameter_cases', return_value=[(6, 3)] * 105):
            with self.assertRaises(ValueError):
                coverage.parameter_audit()

    def test_parameter_audit_must_finish(self):
        self.run.return_value = subprocess.CompletedProcess([], 0, 'Coverage audit passed\n')
        with self.assertRaisesRegex(SystemExit, 'confirm all checkerboard cases'):
            coverage.audit(certificate_env={'LEAN_PATH': str(self.root)})
        self.assertNotIn('正文  14/14', self.out.getvalue())

    def test_standalone_keeps_baseline(self):
        coverage.print_report(*coverage.audit())
        fresh, lean = self.run.call_args_list
        self.assertEqual(fresh.args[0], ['lake', '--no-build', 'build', *coverage.BASELINE_TARGETS])
        self.assertEqual(lean.args[0][:3], ['lake', 'env', 'lean'])
        self.assertNotIn('ThroughSeven', lean.kwargs['input'])
        self.assertNotIn('checkerboard_joint_', lean.kwargs['input'])
        self.assertNotIn('AppendixReuse', lean.kwargs['input'])
        self.assertIn('正文  13/14', self.out.getvalue())
        self.assertIn('全文  14/50', self.out.getvalue())

    def test_joint_runs_inside_build_and_rechecks_every_import(self):
        def run(command, **kwargs):
            if command[-1] == '--stdin':
                work = self.generate.call_args.args[0]
                self.assertTrue(work.is_dir())
                self.assertEqual(kwargs['env']['LEAN_PATH'].split(os.pathsep), [str(work), str(self.root)])
            return SUCCESS

        self.run.side_effect = run
        self.invoke(*JOINT)
        first, *builds, lean, last = self.run.call_args_list
        self.assertEqual(first.args[0], FRESH)
        self.assertEqual(last.args[0], FRESH)
        imports = {name for file in verify.HERE.glob('*.lean')
                   for name in re.findall(r'^import (PEPSProofs\.[\w.]+)$', file.read_text(), re.M)}
        self.assertEqual(set(verify.THROUGH_SEVEN_TARGETS), imports)
        self.assertIn('PEPSProofs.CheckerboardJointComplexity', FRESH)
        self.assertIn('PEPSProofs.CheckerboardSevenSpinGenerated.Checked', FRESH)
        self.assertIn('PEPSProofs.CheckerboardStarTariffs', FRESH)
        self.assertEqual([call.args[0][-1] for call in builds], [name + '.lean' for name in self.modules])
        self.assertTrue(all(call.kwargs['check'] for call in builds))
        self.assertFalse(builds[-1].kwargs['cwd'].exists())
        self.assertIs(lean.kwargs['env'], builds[-1].kwargs['env'])
        self.assertEqual(lean.args[0][0], 'lean')
        self.assertEqual(lean.args[0][-1], '--stdin')
        self.assertIn('16384', builds[-1].args[0])
        self.assertIn('12288', lean.args[0])
        source = lean.kwargs['input']
        self.assertIn('import ThroughSeven', source)
        self.assertIn(coverage.parameter_audit(), source)
        self.assertIn('import PEPSProofs.CheckerboardJointComplexity', source)
        self.assertRegex(source, r'example : PEPSProofs.ReadoutBorn.CheckerboardPaperStatement :=\s+'
                                 r'PEPSProofs.ReadoutBorn.checkerboard_joint_paper')
        names = [name for group in coverage.REVIEWED.values() for name in group]
        names += ['ReadoutBorn.checkerboard_joint_all_parameters', 'ReadoutBorn.checkerboard_joint_paper',
                  'Circuit.checkerSampler', 'Circuit.checkerBasisSampler', 'Circuit.adaptiveSampler']
        names += ['AppendixReuse.checkerboardSeven', 'AppendixReuse.edgeCorrect']
        self.assertIn((coverage.HERE / 'AppendixReuseAudit.lean').read_text(encoding='utf-8'), source)
        self.assertCountEqual(re.findall(r'``PEPSProofs\.([\w.]+)', source), names)
        self.assertIn('matches .thmInfo', source)
        self.assertIn('Lean.collectAxioms name', source)
        self.assertIn('#[``propext, ``Classical.choice, ``Quot.sound]', source)
        self.assertIn('正文  14/14', self.out.getvalue())
        self.assertIn('附录  3/36', self.out.getvalue())
        self.assertIn('全文  17/50', self.out.getvalue())
        self.assertIn('ext:thm:checkerboardseven  →  AppendixReuse.checkerboardSeven', self.out.getvalue())
        self.assertIn('amp:thm:edgecorrect  →  AppendixReuse.edgeCorrect', self.out.getvalue())
        self.assertNotIn('ext:thm:checkerboardeight', self.out.getvalue())
        self.assertNotIn('ext:thm:checkerboardsixthree', self.out.getvalue())
        self.assertNotIn(coverage.CHECKERBOARD_LABEL, coverage.REVIEWED)

    def test_appendix_checks_must_finish(self):
        self.run.return_value = subprocess.CompletedProcess(
            [], 0, 'Checked 105 distinct checkerboard paper instances\nCoverage audit passed\n')
        with self.assertRaisesRegex(SystemExit, 'confirm the appendix dependencies'):
            coverage.audit(certificate_env={'LEAN_PATH': str(self.root)})
        self.assertNotIn('附录', self.out.getvalue())

    def test_reused_labels_must_be_in_appendix(self):
        source = coverage.INDEX.read_text(encoding='utf-8')
        for label in coverage.APPENDIX_REUSE:
            # Swap two valid labels so that the section sizes and ranges still match.
            moved = source.replace(label, 'moved').replace('thm:A', label).replace('moved', 'thm:A')
            with self.subTest(label=label), patch.object(coverage, 'INDEX') as index:
                index.read_text.return_value = moved
                with self.assertRaisesRegex(ValueError, 'Missing appendix theorems'):
                    coverage.audit(certificate_env={})
        self.run.assert_not_called()

    def test_server_omits_memory_only(self):
        self.invoke(*JOINT, '--no-lean-memory-limit')
        for call in self.run.call_args_list[1:-1]:
            cmd = call.args[0]
            self.assertNotIn('-M', cmd)
            self.assertIn('-DwarningAsError=true', cmd)
            self.assertIn('-DrelaxedAutoImplicit=false', cmd)
            self.assertEqual(cmd[cmd.index('-s') + 1], '65536')

    def test_parallel_chunks_wait_for_imports_and_keep_the_full_audit(self):
        data = {'StarWitnessData000', 'StarWitnessData001'}
        proofs = {'StarWitnessProof000', 'StarWitnessProof001'}
        self.modules[:6] = [*sorted(data), 'StarWitnessTable', *sorted(proofs), 'StarWitnessChecked']
        together = Barrier(2, timeout=5)
        compiled = set()

        def run(cmd, **kwargs):
            if cmd[0] == 'lake' or cmd[-1] == '--stdin':
                return SUCCESS
            name = Path(cmd[-1]).stem
            if name in data:
                together.wait()
            elif name == 'StarWitnessTable':
                self.assertTrue(data <= compiled)
            elif name in proofs:
                self.assertIn('StarWitnessTable', compiled)
                together.wait()
            elif name == 'StarWitnessChecked':
                self.assertTrue(proofs <= compiled)
            compiled.add(name)
            return SUCCESS

        self.run.side_effect = run
        self.invoke(*JOINT, '--jobs', '2', '--no-lean-memory-limit')
        first, *builds, lean, last = self.run.call_args_list
        self.assertEqual(first.args[0], FRESH)
        self.assertEqual(last.args[0], FRESH)
        self.assertCountEqual([Path(c.args[0][-1]).stem for c in builds], self.modules)
        self.assertTrue(all('-M' not in c.args[0] and c.kwargs['check'] for c in builds))
        self.assertIn('import ThroughSeven', lean.kwargs['input'])
        self.assertIn('正文  14/14', self.out.getvalue())

    def test_parallel_failure_stops_before_dependent_or_report(self):
        self.modules[:3] = ['StarWitnessProof000', 'StarWitnessProof001', 'StarWitnessChecked']

        def run(cmd, **kwargs):
            if cmd[-1] == 'StarWitnessProof001.lean':
                raise subprocess.CalledProcessError(1, cmd)
            return SUCCESS

        self.run.side_effect = run
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke(*JOINT, '--jobs', '2')
        self.assertNotIn('StarWitnessChecked.lean', [c.args[0][-1] for c in self.run.call_args_list])
        self.assertNotIn('正文', self.out.getvalue())

    def test_missing_parallel_object_blocks_next_import(self):
        self.modules[:3] = ['SingleWitnessData000', 'SingleWitnessData001', 'SingleWitnessTable']
        with patch.object(Path, 'is_file', lambda p: p.name != 'SingleWitnessData000.olean'):
            with self.assertRaisesRegex(RuntimeError, 'SingleWitnessData000.olean'):
                self.invoke(*JOINT, '--jobs', '2')
        self.assertNotIn('SingleWitnessTable.lean', [c.args[0][-1] for c in self.run.call_args_list])
        self.assertNotIn('正文', self.out.getvalue())

    def test_reject_bypasses_before_generation(self):
        for args in [('--audit-coverage',), ('--through-eight', '--audit-coverage'),
                     (*JOINT, '--jobs', '0'), (*JOINT, '--jobs', '-2'),
                     (*JOINT, '--case', 'single'), (*JOINT, '--emit-only', 'old'),
                     (*JOINT, '--integers-only'), (*JOINT, '--lean-path', 'old')]:
            with self.subTest(args=args), redirect_stderr(StringIO()), self.assertRaises(SystemExit) as exc:
                self.invoke(*args)
            self.assertEqual(exc.exception.code, 2)
        self.generate.assert_not_called()
        self.run.assert_not_called()

    def test_preflight_failure_stops_before_generation(self):
        self.run.return_value = subprocess.CompletedProcess([], 1, 'stale')
        with self.assertRaisesRegex(SystemExit, 'stale'):
            self.invoke(*JOINT)
        self.generate.assert_not_called()

    def test_shadow_project_refused(self):
        old = self.root.parent / 'stale'
        (old / 'PEPSProofs').mkdir(parents=True)
        with patch.dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [old, self.root]))):
            with self.assertRaisesRegex(RuntimeError, 'search path'):
                self.invoke(*JOINT)
        self.assertEqual(self.run.call_count, 1)

    def test_incomplete_build_refused(self):
        self.modules.pop(0)
        with self.assertRaisesRegex(RuntimeError, '1695'):
            self.invoke(*JOINT)
        self.assertEqual(self.run.call_count, 1)

    def test_missing_last_object_never_falls_back_to_cache(self):
        with patch.object(Path, 'is_file', lambda p: p.name != 'ThroughSeven.olean'):
            with self.assertRaisesRegex(RuntimeError, 'ThroughSeven.olean'):
                self.invoke(*JOINT)
        self.assertNotIn('正文', self.out.getvalue())

    def test_changed_handwritten_source_blocks_report(self):
        self.copies['FastTariffScratch.lean'] += b' '
        with self.assertRaisesRegex(RuntimeError, 'FastTariffScratch.lean'):
            self.invoke(*JOINT)
        self.assertEqual(self.run.call_args.args[0], FRESH)
        self.assertNotIn('正文', self.out.getvalue())

    def test_failed_module_blocks_audit(self):
        self.run.side_effect = [SUCCESS, subprocess.CalledProcessError(1, 'lean')]
        with self.assertRaises(subprocess.CalledProcessError):
            self.invoke(*JOINT)
        self.assertNotIn('正文', self.out.getvalue())

    def test_lean_and_final_lake_check_must_succeed_before_counting(self):
        for failure in [[subprocess.CompletedProcess([], 1, 'Coverage audit passed\n')],
                        [subprocess.CompletedProcess([], 0, '')],
                        [SUCCESS, subprocess.CompletedProcess([], 1, 'stale')]]:
            with self.subTest(failure=failure), self.assertRaises(SystemExit):
                self.run.side_effect = [SUCCESS] * (1 + len(self.modules)) + failure
                self.invoke(*JOINT)
            self.assertNotIn('正文', self.out.getvalue())

    def test_checkerboard_must_be_unique_and_in_main_text(self):
        source = coverage.INDEX.read_text(encoding='utf-8')
        key = coverage.CHECKERBOARD_LABEL
        duplicate = source.replace('fd:thm:main', key)
        moved = source.replace(key, 'moved').replace('fd:thm:main', key).replace('moved', 'fd:thm:main')
        for bad in (duplicate, moved):
            with patch.object(coverage, 'INDEX') as index, self.assertRaises(ValueError):
                index.read_text.return_value = bad
                coverage.audit(certificate_env={})
        self.run.assert_not_called()


if __name__ == '__main__':
    unittest.main()
