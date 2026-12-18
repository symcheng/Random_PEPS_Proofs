"""Regression and rejection tests for the flagship evidence, without invoking Lean."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flagship import replay as flagship
from flagship import receipts, report
from common import ROOT, scan_code, sha

BASE = ROOT / "evidence"
FIXTURE = (
    "PEPS_ENTRY\tDemo.theorem\t#[propext]\n"
    "PEPS_MODULE\tDemo\t3\t2\t1\n"
    "PEPS_TOTAL\t1\t3\t2\t1\n"
    "PEPS_LINK\tDemo.theorem\t0\tDemo.theorem\t-\tDemo\ttheorem\n"
    "PEPS_LINK\tDemo.theorem\t1\tDemo.helper\tDemo.theorem\tDemo\ttheorem\n"
    "PEPS_REACHED\tDemo.theorem\t2\t1\t2\n"
)


def parse(text):
    return flagship.read_audit(text, {"Demo"}, ["Demo.theorem"])


class AuditTests(unittest.TestCase):
    def test_entry(self):
        entries, counts, _, _, _ = parse(FIXTURE)
        self.assertEqual(entries, {"Demo.theorem": "propext"})
        self.assertEqual(counts["private_theorems"], 1)

    def test_incomplete_or_bad_audit(self):
        for changes in (("#[propext]", "#[propext, sorryAx]"),
                        ("#[propext]", "#[customPostulate]"),
                        ("#[propext]", "#[propext, propext]"),
                        ("PEPS_ENTRY\tDemo.theorem", "PEPS_ENTRY\tDemo.other"),
                        ("PEPS_MODULE\tDemo", "PEPS_MODULE\tOther"),
                        ("PEPS_TOTAL\t1", "PEPS_TOTAL\t2"),
                        ("Demo.helper\tDemo.theorem", "Demo.helper\tDemo.missing")):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                parse(FIXTURE.replace(*changes))
        for row in FIXTURE.splitlines(keepends=True):
            with self.subTest(row=row), self.assertRaises(ValueError):
                parse(FIXTURE.replace(row, ""))
            with self.subTest(duplicate=row), self.assertRaises(ValueError):
                parse(FIXTURE.replace(row, row + row))

    def test_source_guard(self):
        for tactic in ("sorry", "admit", "native_decide"):
            with self.subTest(tactic=tactic), self.assertRaises(ValueError):
                scan_code("theorem bad : True := by " + tactic, "fixture")
        with self.assertRaises(ValueError):
            scan_code("axiom bad : False", "fixture")

    def test_typesetting_and_math(self):
        def stmt(text):
            s = r"\begin{theorem}\label{thm:a}" + text + r"\end{theorem}"
            return flagship.blocks(s)["thm:a"]

        self.assertEqual(stmt(r"\mbox{$D\ge2$}.~Then"), stmt("$D\\ge2$.\nThen"))
        self.assertNotEqual(stmt(r"$D\ge2$"), stmt(r"$D\ge3$"))
        with self.assertRaises(ValueError):
            stmt(r"\end{theorem}\begin{theorem}\label{thm:a}")

    def test_checkerboard_gap(self):
        raw = (BASE / "joint/paper/Parameter105.log").read_text(encoding="utf-8")
        self.assertEqual(len(flagship.paper.read_parameters(raw)), 105)
        with self.assertRaises(ValueError):
            flagship.paper.read_parameters(raw.split("\n", 1)[1])

    def test_recorded_certificate_paths(self):
        with tempfile.TemporaryDirectory() as work:
            job = Path(work) / "input"
            flagship.prepare(BASE, job)
            record = BASE
            flagship.check(BASE, job, record)
            raw = flagship.expand_audit((record / "audit-delta.tsv").read_text(encoding="utf-8"), BASE, job)
            roots = (job / "roots.txt").read_text(encoding="utf-8").splitlines()
            modules = set((job / "modules.txt").read_text(encoding="utf-8").splitlines())
            _, _, _, trees, _ = flagship.read_audit(raw, modules, roots)
            for root in flagship.NEW.values():
                for key in ("LowCorner.checkGrade_eq", "LowCorner.charge_weighted",
                            "FrontierFive.fullObservables_fixedExteriorDecay"):
                    reduced = dict(trees[root])
                    del reduced["PEPSProofs." + key]
                    with self.subTest(root=root, key=key), self.assertRaises(ValueError):
                        flagship.validate_paths({**trees, root: reduced}, modules)

    def test_current_labels_and_ranges(self):
        labels = flagship.main_map()
        self.assertEqual(len(labels), 15)
        self.assertEqual(len(flagship.mapping()), 67)
        self.assertEqual(list(labels)[3], flagship.LOW)
        self.assertEqual(list(labels)[5], flagship.OBS)
        self.assertEqual(flagship.index()[flagship.LOW], (1293, 1307))
        self.assertEqual(flagship.index()[flagship.OBS], (1477, 1501))
        for key, name in flagship.NEW.items():
            self.assertEqual(labels[key][0], name)
        self.assertNotIn("PEPSProofs.FrontierFive.fullObservables", flagship.mapping())
        with self.assertRaises(ValueError):
            flagship.check_statements(r"\begin{theorem}\label{thm:A}A\end{theorem}")

    def test_log_set_must_match_the_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            logs = Path(tmp) / "logs"
            receipts.reconstruct(BASE, logs)
            self.assertEqual(len(list(logs.iterdir())), 73)
            compiled = logs / "compiled.sha256"
            build = logs / "build.json"
            # Replacing both the object hash and its enclosing receipt is still invalid.
            compiled.write_text("f" * 64 + compiled.read_text(encoding="utf-8")[64:], encoding="utf-8")
            meta = json.loads(build.read_text(encoding="utf-8"))
            meta["compiled_sha256"] = sha(compiled)
            build.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "mismatch"):
                flagship.collect(BASE, Path(tmp) / "input", logs, Path(tmp) / "record")

    def test_printed_report_and_direct_uses(self):
        text = (BASE / "Report.log").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp) / "input"
            flagship.prepare(BASE, job)
            raw = flagship.expand_audit((BASE / "audit-delta.tsv").read_text(encoding="utf-8"), BASE, job)
            roots = (job / "roots.txt").read_text(encoding="utf-8").splitlines()
            modules = set((job / "modules.txt").read_text(encoding="utf-8").splitlines())
            ax, _, _, trees, _ = flagship.read_audit(raw, modules, roots)
        types, edges, _ = report.parse(text, ax, trees, modules)
        self.assertEqual(list(types), roots)
        self.assertEqual(len(edges), 1682)
        self.assertEqual(len({row[0] for row in edges}), 122)
        main = set(flagship.mapping())
        self.assertEqual(sum(n in main for n, *_ in edges), 1022)
        for root in flagship.NEW.values():
            edge = (root, root.replace(".Paper.", "."), "theorem", "FlagshipResults")
            self.assertIn(edge, edges)
            row = "Edge\t" + "\t".join(edge) + "\n"
            for change in ("", row + row, row.replace("\ttheorem\t", "\tconstant\t"),
                           row.replace("\tFlagshipResults", "\tUnknownModule")):
                with self.subTest(root=root, change=change), self.assertRaises(ValueError):
                    report.parse(text.replace(row, change), ax, trees, modules)
        for before, after in (("Axioms\t", "NotAxioms\t"), ("[propext,", "[sorryAx,"),
                              ("Checked 127", "Checked 126"), ("def " + report.DEFINITIONS[4], "def Other")):
            with self.subTest(change=after), self.assertRaises(ValueError):
                report.parse(text.replace(before, after, 1), ax, trees, modules)

    def test_worker_records(self):
        summary = {"commands": 71, "joint_audit_sha256": "a" * 64}
        runs = [dict(worker=name, start_utc=f"2026-12-18T00:00:0{i}Z",
                     finish_utc="2026-12-18T01:00:00Z", exit_code="0",
                     commands="71", joint_audit_sha256=summary["joint_audit_sha256"])
                for i, name in enumerate(("a", "b", "c", "a"))]
        flagship.validate_runs(runs, summary)
        for bad in (runs[:-1], runs[:-1] + [runs[0]],
                    runs[:-1] + [dict(runs[-1], exit_code="1")],
                    runs[:-1] + [dict(runs[-1], joint_audit_sha256="b" * 64)]):
            with self.assertRaises(ValueError):
                flagship.validate_runs(bad, summary)


if __name__ == "__main__":
    unittest.main()
