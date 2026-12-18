"""Fast positive and adversarial checks of the release gates, without Lean."""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import audit
import common
import paper
import replay
import routes
import verify_release


class ReleaseTest(unittest.TestCase):
    def test_review(self):
        mapping = common.main_map()
        self.assertEqual(len(mapping), 14)
        self.assertEqual(sum(map(len, mapping.values())), 66)
        self.assertIn("PEPSProofs.Circuit.adaptiveSampler", mapping["ext:thm:checkerboardsixqubits"])
        self.assertIn("PEPSProofs.Circuit.stripArithmetic", mapping["thm:striplog"])
        self.assertIn("PEPSProofs.GaugeGrouping.torusGaugeGrouping_fixed_sampling",
                      mapping["thm:invertiblegrouping"])
        self.assertEqual(len(common.project_targets()), 399)
        self.assertIn("example : CheckerboardPaperStatement =", paper.parameter_source())
        self.assertEqual(paper.parameter_source().count("theorem case_"), 105)

    def test_forbidden_tokens(self):
        common.scan_code("/- outer /- axiom -/ admit -/ #check True -- sorry\n", "comment")
        for token in ("sorry", "admit", "sorryAx", "native_decide", "axiom"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                common.scan_code('#check "--" /- end -/ ' + token, "bad.lean")

    def test_main_entries_and_direct_edges(self):
        name = "PEPSProofs.Example.thm"
        valid = (f"Axioms\t{name}\t[propext]\nStatement {name}\nTrue\nEndStatement\n"
                 f"Edge\t{name}\tPEPSProofs.foo\ttheorem\nChecked 1 main-text declarations\n")
        with patch.object(paper, "main_map", return_value={"sample": (name,)}):
            self.assertEqual(paper.read_report(valid)[2][name], "True")
            wrapped = valid.replace("[propext]", "[propext,\n Classical.choice,\n Quot.sound]")
            self.assertEqual(paper.read_report(wrapped)[0],
                             [("sample", name, "Classical.choice, Quot.sound, propext")])
            for text in (valid + valid, valid.replace("propext", "untrusted"),
                         wrapped.replace("Quot.sound", "untrusted"),
                         wrapped.replace("Quot.sound", "propext"),
                         wrapped.replace("Quot.sound]", "Quot.sound"),
                         wrapped + "Axioms\tbad\t[incomplete\n",
                         valid.replace("Statement ", "Lost "), valid.replace("Edge\t", "Missing\t"),
                         valid.replace("Example", "Shadow")):
                with self.assertRaises(ValueError):
                    paper.read_report(text)

    def test_parameter_count_is_not_enough(self):
        text = "".join(f"PEPSProofs.ReadoutBorn.ParameterAudit.case_{d}_{p} depends on axioms []\n"
                       for d, p in common.coverage.parameter_cases())
        text += "Checked 105 distinct checkerboard paper instances\n"
        self.assertEqual(len(paper.read_parameters(text)), 105)
        for replacement in ("6_4", "17_9"):
            with self.assertRaises(ValueError):
                paper.read_parameters(text.replace("case_6_3 ", "case_" + replacement + " "))

    def test_inventory(self):
        text = "PEPS_MODULE\tA\t4\t3\t2\nPEPS_TOTAL\t1\t4\t3\t2\n"
        self.assertEqual(audit.validate_inventory(text, {"A"})["private_theorems"], 2)
        for bad, names in [(text, {"A", "B"}), (text + text, {"A"}),
                           (text.replace("\t3\t2", "\t3\t4"), {"A"}),
                           (text.replace("TOTAL\t1", "TOTAL\t2"), {"A"})]:
            with self.assertRaises(ValueError):
                audit.validate_inventory(bad, names)

    def test_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            f, manifest = base / "a", base / "manifest"
            f.write_bytes(b"abc")
            digest = common.sha(f)
            common.write_hashes(manifest, {"a": digest})
            self.assertEqual(common.checked_files(base, manifest), {"a": digest})
            for name in ("../a", "./a", "/outside", "a\n" + digest + "  a"):
                common.write_hashes(manifest, {name: digest})
                with self.assertRaises(ValueError):
                    common.checked_files(base, manifest)
            common.write_hashes(manifest, {"a": digest})
            f.write_bytes(b"def")
            with self.assertRaises(ValueError):
                common.checked_files(base, manifest)

    def test_unknown_object(self):
        audit.check_objects({"A/B.olean": "x", "A/B.ir": "y"}, {"A.B"})
        for files in ({}, {"A/B.olean": "x", "Stale.olean": "z"}):
            with self.assertRaises(ValueError):
                audit.check_objects(files, {"A.B"})

    def test_guard_requires_complete_axiom_output(self):
        for name, claims in {**audit.SUPPLEMENTS, **audit.JOINT_GUARDS}.items():
            log = "".join(f"'PEPSProofs.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                          for n in claims)
            audit.check_guard(name, log)
            for bad in (log.split("\n", 1)[1], log + log, log.replace("propext", "sorryAx"),
                        log + "warning: guard incomplete\n"):
                with self.subTest(name=name), self.assertRaises(ValueError):
                    audit.check_guard(name, bad)

    def test_no_inherited_cache_or_toolchain(self):
        with patch.dict(os.environ, {"ELAN_TOOLCHAIN": "stale", "LEAN_PATH": "stale",
                                   "LAKE_OVERRIDE_LEAN": "1", "LAKE_ARTIFACT_CACHE": "true",
                                   "LAKE_CACHE_DIR": "/stale"}):
            env = replay.replay_env(4)
        self.assertFalse({"ELAN_TOOLCHAIN", "LEAN_PATH", "LAKE_OVERRIDE_LEAN"} & set(env))
        self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "false")
        self.assertEqual(env["LAKE_NO_CACHE"], "true")
        self.assertEqual(env["LAKE_CACHE_DIR"], "")

    def test_require_proof_references(self):
        log = ("PEPS_LINK\tr\t0\tr\t-\tA\ttheorem\n"
               "PEPS_LINK\tr\t1\tp\tr\tB\tconstant\n"
               "PEPS_LINK\tr\t2\tq\tp\tC\ttheorem\n"
               "PEPS_REACHED\tr\t8\t3\t3\n")
        self.assertEqual(routes.read_paths(log, "ABC", ["r"])[1]["r"], (8, 3, 3))
        for bad in (log + log, log.replace("\t1\t", "\t3\t"),
                    log.replace("\tp\tC", "\tq\tC"), log.replace("8\t3", "8\t2")):
            with self.assertRaises(ValueError):
                routes.read_paths(bad, "ABC", ["r"])

    def test_trace_must_mention_this_source_and_object(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            obj, f = d / "A.olean", d / "A.lean"
            f.write_text("example : True := trivial\n")
            msg = f"lean {f} -o {obj} -i A.ilean --setup A.json --json"
            def run(flag, message):
                (d / "A.trace").write_text(json.dumps({
                    "synthetic": flag, "log": [{"message": message}]}))
                return list(audit.fresh_traces({"A": f}, {"A.olean": "object"}))
            with patch.object(audit, "OBJECTS", d):
                self.assertEqual(run(False, msg), [("A", common.sha(f), "object")])
                for flag, log in ((True, msg), (False, msg.replace("A.lean", "B.lean")),
                                  (False, msg.replace("A.olean", "B.olean"))):
                    with self.assertRaises(ValueError):
                        run(flag, log)

    def test_distribution_manifest_is_exhaustive(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            for name in ("LICENSE", "lean/LICENSE"):
                (root / name).write_bytes(b"test")
            manifest = root / "SHA256SUMS"
            common.write_hashes(manifest, {f: common.sha(root / f) for f in ("LICENSE", "lean/LICENSE")})
            self.assertEqual(verify_release.verify_tree(root), 2)
            (root / "extra").write_bytes(b"unlisted")
            with self.assertRaises(ValueError):
                verify_release.verify_tree(root)

    def test_cannot_ship_build_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            files = ("LICENSE", "lean/LICENSE", "A.olean")
            for name in files:
                (root / name).write_bytes(b"artifact")
            common.write_hashes(root / "SHA256SUMS", {f: common.sha(root / f) for f in files})
            with self.assertRaises(ValueError):
                verify_release.verify_tree(root)

    def test_axiom_list_requires_exact_syntax(self):
        self.assertEqual(common.parse_axioms("[propext, Quot.sound]"), "Quot.sound, propext")
        for s in ("propext", "[,propext]", "[Quot.sound,Quot.sound]", "[sorryAx]"):
            with self.assertRaises(ValueError):
                common.parse_axioms(s)

    def test_never_reuse_a_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            with patch.object(replay, "inputs", return_value={}), self.assertRaises(FileExistsError):
                replay.prepare(Path(tmp), None)


if __name__ == "__main__":
    unittest.main()
