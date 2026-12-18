"""Fast checks of the audit runner and offline verifier. These tests never run Lean."""

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import checker_audits as checker


def example_log(audit):
    lines = [f"'{n}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
             for n in audit.names]
    if audit.environment:
        lines.append("Checked axioms for 1200 PEPSProofs theorem declarations")
    return ("\n".join(lines + [audit.confirmation, ""])).encode()


class CheckerAudits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audits, cls.pairs = checker.catalog()
        cls.sample = [a for a in cls.audits if a.file == checker.BINARY
                      or a.file == "CheckerboardSevenTracedRowsAudit.lean"]

    def test_sources_and_spin_coverage(self):
        self.assertEqual(len(self.audits), 358)
        self.assertEqual(sum(len(a.names) for a in self.audits), 2614)
        self.assertEqual(sum(len(a.edges) for a in self.audits), 29358)
        self.assertEqual(len({tuple(sorted((a, b))) for a, b, *_ in self.pairs}), 11026)
        self.assertEqual(sum(p[2] for p in self.pairs), 1975004)
        self.assertEqual(sum(p[3] for p in self.pairs), 247296)
        for audit in self.audits:
            entries, count = checker.check_log(audit, example_log(audit))
            self.assertEqual(len(entries), len(audit.names))
            self.assertEqual(count, "1200" if audit.environment else "")

    def test_reject_incomplete_or_contaminated_logs(self):
        binary, audit = self.sample
        log = example_log(audit)
        scan = b"Checked axioms for 1200 PEPSProofs theorem declarations\n"
        for bad in (log.replace(scan, b""), log.replace(scan, scan + scan),
                    log.replace(b"1200", b"0"), log.replace(b"propext", b"sorryAx"),
                    log.replace(b"propext", b"Quot.sound"), log + b"warning: diagnostic\n",
                    log.replace(audit.names[0].encode(), audit.names[1].encode()),
                    log.replace(b"Checked 33", b"Checked 32"), log[:-2]):
            with self.assertRaises(ValueError):
                checker.check_log(audit, bad)
        log = example_log(binary)
        with self.assertRaises(ValueError):
            checker.check_log(binary, log.replace(b"PEPSProofs", b"OtherNamespace"))
        with self.assertRaises(ValueError):
            checker.check_log(binary, log.replace(b"6 direct", b"5 direct"))
        spin = next(a for a in self.audits if a.file == checker.SPIN)
        with self.assertRaises(ValueError):
            checker.check_log(spin, example_log(spin).replace(b"247296", b"247295"))

    def test_reject_inconsistent_axioms_across_files(self):
        audit = self.sample[0]
        second = audit._replace(file="CheckerboardSecondAudit.lean")
        log = example_log(audit)
        logs = {checker.log_name(audit): (0, log),
                checker.log_name(second): (0, log.replace(b"propext,\n ", b""))}
        with self.assertRaisesRegex(ValueError, "Inconsistent axiom reports"):
            checker.reports([audit, second], [], logs)

    def test_isolated_process_and_flags(self):
        audit = self.sample[0]

        def inspect(command, *, cwd, stdin, stdout, stderr):
            self.assertEqual(command, ["lean", "-j2", "-s", "65536", "-DwarningAsError=true",
                                       "-DrelaxedAutoImplicit=false", audit.file])
            self.assertEqual((stdin, stdout, stderr),
                             (subprocess.DEVNULL, subprocess.PIPE, subprocess.STDOUT))
            self.assertEqual([f.name for f in Path(cwd).glob("*.lean")], [audit.file])
            self.assertEqual((Path(cwd) / audit.file).read_bytes(), audit.source)
            self.assertEqual((Path(cwd) / "lean-toolchain").read_bytes(),
                             (checker.ROOT / "lean-toolchain").read_bytes())
            return subprocess.CompletedProcess(command, 0, example_log(audit))

        with patch.object(subprocess, "run", side_effect=inspect):
            self.assertEqual(checker.execute(audit).stdout, example_log(audit))

    def test_replay_and_offline_tampering(self):
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(checker, "catalog", return_value=(self.sample, [])), \
                patch.dict(os.environ, LEAN_PATH=tmp), redirect_stdout(io.StringIO()):
            out = Path(tmp) / "out"
            with self.assertRaisesRegex(ValueError, "Build the imported module"):
                checker.replay(out, 2)
            for audit in self.sample:
                for line in audit.source.decode().splitlines():
                    if line.startswith("import PEPSProofs."):
                        target = Path(tmp, *line.split()[1].split(".")).with_suffix(".olean")
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.touch()

            def process(audit):
                return subprocess.CompletedProcess([], 0, example_log(audit))

            with patch.object(checker, "execute", side_effect=process):
                checker.replay(out, 2)
                with self.assertRaisesRegex(ValueError, "new directory"):
                    checker.replay(out, 2)
            checker.verify(out)
            for table in out.glob("*.tsv"):
                original = table.read_bytes()
                table.write_bytes(original + b"unexpected\n")
                with self.assertRaisesRegex(ValueError, table.name):
                    checker.verify(out)
                table.write_bytes(original)
            log = next((out / "logs").iterdir())
            log.write_bytes(log.read_bytes().replace(b"propext", b"unknown"))
            with self.assertRaises(ValueError):
                checker.verify(out)
            log.unlink()
            with self.assertRaisesRegex(ValueError, "Missing"):
                checker.verify(out)

            def fail(audit):
                return subprocess.CompletedProcess([], 7, example_log(audit))

            rejected = Path(tmp) / "rejected"
            with patch.object(checker, "execute", side_effect=fail) as run:
                with self.assertRaisesRegex(ValueError, "exited 7"):
                    checker.replay(rejected, 2)
                self.assertEqual(run.call_count, len(self.sample))
            self.assertFalse((rejected / "receipts.tsv").exists())


if __name__ == "__main__":
    unittest.main()
