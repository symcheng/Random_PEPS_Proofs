"""Small, offline tests for the release selection, comparison and ZIP writer."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch
import xml.etree.ElementTree as XML
import zipfile

import common
import diagram
import package
import refinements


class PackageTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tmp = Path(folder.name).resolve()

    def test_snapshot(self):
        files = package.source_files()
        for path in files.values():
            self.assertTrue(path.is_file() and path.resolve() == path, path)
        auxiliary = [p for p in files if p.startswith(("notes/theory_2026-12-01/",
                                                       "notes/theory_2026-12-02/"))]
        self.assertIn("lean/theorem_index.tsv", files)
        self.assertFalse(any(p.endswith((".tex", ".bib", ".bbl")) for p in files))
        self.assertEqual(len(auxiliary), 13)
        self.assertEqual(sum(p.endswith(".tsv") for p in auxiliary), 2)
        self.assertEqual(len(package.evidence_files()), 410)
        self.assertEqual(sum(n.startswith("project/checkerboard/logs/")
                             for n in package.evidence_files()), 358)

    def test_review_index_integrity(self):
        source = package.read(common.coverage.INDEX)
        main, appendix = common.coverage.theorem_ranges(source)
        self.assertEqual(list(main), list(common.main_map()))
        self.assertEqual(len(appendix), 36)
        for bad in (source.replace("label", "title"), source.replace("1294", "1185"),
                    source.replace("1185", "1177"), source.replace("thm:A", "thm:phase"),
                    source.replace("main\tthm:A", "appendix\tthm:A"),
                    source.rsplit("\n", 2)[0], source.replace("thm:A", "thm:A\textra")):
            with self.assertRaises(ValueError):
                common.coverage.theorem_ranges(bad)

    def test_live_and_archived_tools(self):
        live = package.audit.tool_hashes()
        archive = common.ROOT / "evidence"
        package.verify.check_tools(archive, archived=True)
        with self.assertRaises(ValueError):
            package.verify.check_tools(archive)
        for stage in ("project", "joint"):
            folder = self.tmp / stage
            folder.mkdir()
            common.write_hashes(folder / "tools.sha256", live)
        package.verify.check_tools(self.tmp)
        with self.assertRaisesRegex(ValueError, "Unexpected archived tools"):
            package.verify.check_tools(self.tmp, archived=True)
        for key in ("release/audit.py", *package.provenance.PUBLIC_CHANGES):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Different public"):
                package.provenance.check_archived_tools(archive, {**live, key: "0" * 64})

    def test_reconstruct_archived_inputs(self):
        files = common.inputs()
        live = package.audit.tool_hashes()
        archive = common.ROOT / "evidence"
        for change in ({"lean/Audit.lean": "0" * 64}, {"lean/lean-toolchain": "1" * 64}):
            self.assertTrue(change.keys() <= files.keys())
            with patch.object(package.provenance, "inputs", return_value={**files, **change}):
                with self.assertRaisesRegex(ValueError, "Cannot reconstruct"):
                    package.provenance.check_archived_tools(archive, live)

    def test_only_direct_theorems(self):
        mapping = {"label": ("PEPSProofs.root",)}
        with patch.dict(diagram.SELECTION, {"label": ("a", "b", "root", "fact", "m")}, clear=True):
            record = ("PEPSProofs.root", "PEPSProofs.fact", "theorem")
            self.assertEqual(diagram.selected_edges(mapping, [record])[0][4], record[1])
            for edges in ([], [record, record], [(*record[:2], "constant")],
                          [("PEPSProofs.other", *record[1:])]):
                with self.assertRaises(ValueError):
                    diagram.selected_edges(mapping, edges)

    def overview_data(self):
        """Use the reviewed entry lists and small synthetic paths, without a replay."""
        mapping = diagram.main_map()
        self.assertEqual(list(mapping), list(diagram.SELECTION))
        owners = refinements.names()
        self.assertEqual(set(owners.values()), set(diagram.SUPPORT))
        self.assertEqual(set(diagram.SUPPORT_REFERENCES), set(diagram.SUPPORT))
        names = ["PEPSProofs.other"]
        axioms = ", ".join(sorted(common.STANDARD))

        def entries(group, sample, reference, kind):
            self.assertIn(sample, group)
            index = len(names)
            names.append(reference)
            # The selected reference need not be the first hop in the list.
            return [{"n": n, "axioms": axioms,
                     "direct": [[0, 0], [index, kind]] if n == sample else []} for n in group]

        labels, support = [], []
        for key, (en, zh, n, dep, _) in diagram.SELECTION.items():
            sample = "PEPSProofs." + n
            lemma = "PEPSProofs." + dep if dep.startswith("Flagship.") else sample.rsplit(".", 1)[0] + "." + dep
            labels.append({"key": key, "title": [en, zh], "sample": sample, "lemma": lemma,
                           "entries": entries(mapping[key], sample, lemma, 1)})
        for stem, (en, zh, short) in diagram.SUPPORT.items():
            group = [n for n, owner in owners.items() if owner == stem]
            sample, = (n for n in group if n.endswith("." + short))
            ref, kind = diagram.SUPPORT_REFERENCES[stem]
            self.assertEqual(kind, int(stem not in ("Registers", "CostBounds")), stem)
            support.append({"key": "support:" + stem, "title": [en, zh], "sample": sample,
                            "lemma": ref, "entries": entries(group, sample, ref, kind)})
        counts = (36796, 7064, 11835, 19460, 21245, 29692, 40342, 44847)
        tables = [{"star": k, "rows": str(n)} for k, n in zip(common.star.STARS, counts)]
        pars = [(d, p, axioms) for d, p in common.coverage.parameter_cases()]
        return {"labels": labels, "support": support, "names": names, "tables": tables, "pars": pars}

    def test_overview_order_and_xml(self):
        data = self.overview_data()
        ranges = diagram.review_positions()
        self.assertEqual([row["key"] for row in data["labels"]], list(ranges))
        self.assertEqual(ranges["thm:A"][:2], (1090, 1097))
        self.assertEqual(ranges["bias:thm:constant"][:2], (1687, 1703))
        review = package.read(common.LEAN / "MAIN_THEOREMS.md").splitlines()
        for key, (start, end, row) in ranges.items():
            self.assertIn(key, review[row - 1])
            self.assertIn(f"lines {start}–{end}", review[row - 1])
        self.assertEqual(diagram.source_location(diagram.CHECKER, "ThroughSeven"),
                         ("lean/StarCertificate/ThroughSeven.lean", 35))
        for section, groups, total in (("labels", 15, 67), ("support", 7, 60)):
            self.assertEqual(len(data[section]), groups)
            self.assertEqual(sum(len(g["entries"]) for g in data[section]), total)
        rows = data["labels"] + data["support"]
        svg = "{http://www.w3.org/2000/svg}"
        for zh in (False, True):
            with self.subTest(zh=zh):
                root = XML.fromstring(diagram.overview(copy.deepcopy(data), zh))
                self.assertEqual(root.tag, svg + "svg")
                visible = " ".join(node.text or "" for node in root.iter(svg + "text"))
                self.assertIn("211,281", visible)
                self.assertIn("2026-12-18", visible)
                groups = root.findall(svg + "g[@data-key]")
                self.assertEqual([g.get("data-key") for g in groups], [r["key"] for r in rows])
                self.assertEqual(len(list(root.iter(svg + "a"))), 127)
                # A numerical certificate should not make its theorem look like a warning.
                # Compare like-numbered stripes while allowing different entry counts.
                for i, group in enumerate(groups[:len(data["labels"])]):
                    stripe = groups[i % 2]
                    for attr in ("fill", "stroke"):
                        self.assertEqual([e.get(attr) for e in group if e.get(attr)],
                                         [e.get(attr) for e in stripe if e.get(attr)],
                                         group.get("data-key"))
                    marks = {e.get("fill") for e in group.iter(svg + "rect") if e.get("class") == "mark"}
                    self.assertLessEqual(marks, {e.get("fill") for e in groups[0].iter(svg + "rect")
                                                 if e.get("class") == "mark"})
                for group, row in zip(groups, rows):
                    key = row["key"]
                    with self.subTest(key=key):
                        self.assertIn(row["title"][int(zh)], "".join(group.itertext()))
                        self.assertEqual(group.get("data-count"), str(len(row["entries"])))
                        if not key.startswith("support:"):
                            reference, theorem = row["lemma"], 1
                        else:
                            reference, theorem = diagram.SUPPORT_REFERENCES[key.removeprefix("support:")]
                        self.assertEqual(group.get("data-reference"), reference)
                        self.assertEqual(group.get("data-kind"), "theorem" if theorem else "constant")
                        links = list(group.iter(svg + "a"))
                        self.assertEqual(len(links), len(row["entries"]))
                        for link, entry in zip(links, row["entries"]):
                            name = entry["n"]
                            self.assertEqual(link.get("href"), f"DEPENDENCIES.html#{key}/{name}")
                            self.assertIn(name, link.findtext(svg + "title", ""))

        with self.assertRaises(ValueError):
            diagram.overview({**data, "support": data["support"][:-1]})
        with self.assertRaises(ValueError):
            diagram.overview({**data, "labels": data["labels"][:-1] + [data["labels"][0]]})
        for section in ("labels", "support"):
            bad = copy.deepcopy(data)
            bad[section][0]["entries"].reverse()
            with self.subTest(section=section), self.assertRaises(ValueError):
                diagram.overview(bad)
        bad = copy.deepcopy(data)
        registers = next(r for r in bad["support"] if r["key"] == "support:Registers")
        sample = next(e for e in registers["entries"] if e["n"] == registers["sample"])
        sample["direct"][-1][1] = 1
        with self.assertRaises(ValueError):
            diagram.overview(bad)

    def test_embedding_protects_the_page(self):
        data = {"sample": "</script><script>untrusted()</script>"}
        page = diagram.explorer(data)
        payload = page.split('id="source">')[1].split("</script>")[0]
        self.assertNotIn("<", payload)
        self.assertEqual(json.loads(payload), data)
        self.assertNotIn("/*EMBED_PROOF_INDEX*/", page)

    def test_only_test_duration_may_vary(self):
        base, other = self.tmp / "a", self.tmp / "b"
        name = "project/tests/project.log"
        for d, seconds in ((base, 10), (other, 11)):
            (d / name).parent.mkdir(parents=True)
            (d / name).write_text(f"Ran 37 tests in {seconds}.3s\n\nOK\n")
            (d / "statement").write_text("fixed")
        def compare():
            return package.compare_files(base, other,
                                         {k: common.sha(other / k) for k in (name, "statement")})
        self.assertEqual(compare(), {name})
        (other / "statement").write_text("changed")
        with self.assertRaises(ValueError):
            compare()
        (other / "statement").write_text("fixed")
        (other / name).write_text("Ran 36 tests in 11.3s\n\nOK\n")
        with self.assertRaises(ValueError):
            compare()

    def test_omitted_or_failed_run(self):
        def t(s):
            return f"2000-01-01T00:00:{s:02d}+00:00"
        def times(key):
            return {"prerequisites_repeat": (2, 4), "project_build": (5, 15), "stars": (8, 16),
                    "project": (16, 19), "join": (17, 20), "joint": (21, 25), "evidence": (26, 28),
                    "replay.py": (0, 32)}.get(key, (0, 1))
        def step(name):
            a, b = times(name)
            return {"stage": name, "start": t(a), "finish": t(b), "seconds": b - a, "exit_code": 0}
        def record(scheme, key, size):
            a, b = times(key) if scheme == "coordinated" else {
                "project_build": (1, 10), "project": (11, 13),
                "stars": (14, 25), "joint": (26, 30)}[key]
            return {"first": t(a), "last": t(b), "files": size}
        data = {"input_manifest": package.provenance.ARCHIVED_INPUTS, "software": {"lean": "4.36.0-rc1"},
                "command": {"threads": 1, "jobs": 1, "packages": "pinned_external_checkouts"},
                "disk_KiB": {"external_packages": 2, "project_build": 3, "certificate_build": 4,
                             "audit_evidence": 1, "whole_workspace": 12},
                "executions": {"command": [step("replay.py")],
                               "coordinated": [step(s) for s in sorted(package.STAGES)]},
                "artifacts": {scheme: {k: record(scheme, k, n) for k, n in a.items()}
                              for scheme, a in package.ARTIFACTS.items()}}
        package.check_runs(data)
        with self.assertRaisesRegex(ValueError, "Different snapshot"):
            package.check_runs({**data, "input_manifest": common.INPUTS_DIGEST})
        for name in data["executions"]:
            for key, new in (("exit_code", 1), ("seconds", 99), ("stage", "other")):
                bad = copy.deepcopy(data)
                bad["executions"][name][0][key] = new
                with self.assertRaises(ValueError):
                    package.check_runs(bad)
        bad = copy.deepcopy(data)
        bad["artifacts"]["coordinated"]["stars"]["first"] = t(16)
        with self.assertRaisesRegex(ValueError, "overlap"):
            package.check_runs(bad)
        bad = copy.deepcopy(data)
        bad["artifacts"]["command"]["project"]["last"] = t(15)
        with self.assertRaisesRegex(ValueError, "order"):
            package.check_runs(bad)
        bad = copy.deepcopy(data)
        bad["disk_KiB"].pop("audit_evidence")
        with self.assertRaisesRegex(ValueError, "disk"):
            package.check_runs(bad)

    def test_reject_truncated_parameter_after_summary(self):
        row = "PEPSProofs.ReadoutBorn.ParameterAudit.case_{}_{} depends on axioms [propext]\n"
        footer = "Checked 105 distinct checkerboard paper instances\n"
        body = "".join(row.format(d, p) for d, p in common.coverage.parameter_cases())
        package.check_parameter_log(body + footer)
        for bad in (body + footer * 2, body + footer + row.format(6, 3)[:-2],
                    footer + body, body.replace("case_7_2", "case_7_3") + footer):
            with self.assertRaises(ValueError):
                package.check_parameter_log(bad)

    def test_supporting_axiom_audits(self):
        named = refinements.names()
        self.assertEqual(len(named), 60)
        self.assertTrue(set("lean/" + k for k in refinements.SOURCE) <= package.source_files().keys())
        self.assertEqual(len(refinements.FILES) + 1, len(package.supporting_files()))
        for stem in (*refinements.CHECKED, *refinements.EXTRA):
            entries = [n for n, owner in named.items() if owner == stem]
            lines = [f"'{n}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
                     for n in entries]
            raw = "".join(lines)
            rows = refinements.check_log(stem, raw)
            self.assertEqual([n for n, _ in rows], entries)
            for bad in ("".join(lines[:-1]), raw + lines[0], raw.replace("propext", "sorryAx", 1),
                        raw.replace("Quot.sound", "propext", 1), raw + "unexpected output\n"):
                with self.assertRaises(ValueError):
                    refinements.check_log(stem, bad)

    def test_supporting_run_order(self):
        package.distinct_runs({"refinements/run.json"})
        with self.assertRaisesRegex(ValueError, "independent"):
            package.distinct_runs({"project/tests/release.log"})
        def stamp(n):
            return f"2026-01-01T00:00:{n:02}+00:00"
        runs = {"executions": {"command": [{"finish": stamp(17)}]}}
        record = {"start": stamp(22), "finish": stamp(23)}
        for key in ("inputs", "objects", "summary"):
            path = self.tmp / (key + (".json" if key == "summary" else ".sha256"))
            path.write_text("proof receipt")
            record[key + "_sha256"] = common.sha(path)
        path = self.tmp / "run.json"
        path.write_text(json.dumps(record))
        package.check_support_run(path, self.tmp, runs, "command")
        for change in ({"start": stamp(16)}, {"finish": stamp(20)}, {"objects_sha256": "changed"}):
            path.write_text(json.dumps({**record, **change}))
            with self.assertRaises(ValueError):
                package.check_support_run(path, self.tmp, runs, "command")

    def test_extended_inventory_adds_every_supporting_module(self):
        joint = self.tmp / "joint"
        joint.mkdir()
        base = "import Inventory\nimport Paths\nimport Audit\nimport ThroughSeven\n"
        body = "\nset_option maxHeartbeats 0\n#audit_project\n#audit_paths\n"
        (joint / "InventoryRun.lean").write_text(base + body)
        source = refinements.review_source(self.tmp)
        self.assertTrue(source.startswith(base) and source.endswith(body))
        for mod in refinements.MODULES:
            self.assertIn("import " + mod + "\n", source)
        modules = joint / "modules.txt"
        modules.write_text("".join(f"Module{i}\n" for i in range(4236)))
        self.assertEqual(len(refinements.modules(self.tmp)), 4244)
        modules.write_text(modules.read_text().replace("Module25\n", "Registers\n"))
        with self.assertRaises(ValueError):
            refinements.modules(self.tmp)

        def inventory(items):
            total = sum(items.values())
            lines = [f"PEPS_MODULE\t{name}\t{n + 1}\t{n}\t0\n" for name, n in items.items()]
            lines.append(f"PEPS_TOTAL\t{len(items)}\t{total + len(items)}\t{total}\t0\n")
            return "".join(lines)

        old = inventory({"First": 1})
        owners = list(refinements.names().values())
        data = {"First": 1, **{s: owners.count(s) for s in refinements.MODULES}}
        package.check_extended_inventory(old, inventory(data))
        for key in ("First", "Registers"):
            bad = inventory({**data, key: 0})
            with self.assertRaises(ValueError):
                package.check_extended_inventory(old, bad)
        with self.assertRaisesRegex(ValueError, "one total"):
            package.check_extended_inventory("".join(reversed(old.splitlines(True))), inventory(data))

    def test_reject_changed_supporting_log(self):
        folder = self.tmp / "refinements"
        folder.mkdir()
        name = "refinements/Registers.log"
        (self.tmp / name).write_text("incomplete")
        with self.assertRaises(ValueError):
            package.compare_files(self.tmp, self.tmp, {name: "0" * 64})

    def test_archive_is_repeatable(self):
        root = self.tmp / "root"
        root.mkdir()
        for f in ("z.txt", "a.txt", "说明.txt"):
            (root / f).write_text(f, encoding="utf-8")
        a, b = self.tmp / "a.zip", self.tmp / "b.zip"
        package.write_zip(root, a)
        (root / "a.txt").touch()
        package.write_zip(root, b)
        self.assertEqual(common.sha(a), common.sha(b))
        with zipfile.ZipFile(a) as z:
            self.assertEqual(z.namelist(), sorted(z.namelist()))
            for info in z.infolist():
                self.assertTrue(info.filename.startswith(package.NAME + "/"))
                self.assertEqual(info.date_time, (2026, 12, 18, 0, 0, 0))
                self.assertEqual(info.external_attr >> 16 & 0o777, 0o644)
        with self.assertRaises(FileExistsError):
            package.write_zip(root, a)

    def test_symlinks_and_extra_files(self):
        out = self.tmp / "out"
        out.mkdir()
        normal = out / "x"
        normal.write_text("input")
        package.exact_files(out, {"x"})
        with self.assertRaises(ValueError):
            package.exact_files(out, set())
        link = out / "y"
        link.symlink_to(normal)
        with self.assertRaises(ValueError):
            package.copy_files({"other": link}, out)
        with self.assertRaises(ValueError):
            package.write_zip(out, self.tmp / "test.zip")

    def test_archive_reader_rejects_changed_or_extra_members(self):
        spec = importlib.util.spec_from_file_location("verify_v11", common.ROOT / "verify.py")
        public = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(public)
        name = "generated/small.lean"
        expected = {name: hashlib.sha256(b"test").hexdigest()}
        path = self.tmp / "fixture.zip"
        def create(entries):
            with zipfile.ZipFile(path, "w") as archive:
                for rel, kind, data in entries:
                    item = zipfile.ZipInfo("test/" + rel)
                    item.external_attr = ((kind | 0o644) << 16)
                    item.compress_type = zipfile.ZIP_DEFLATED
                    archive.writestr(item, data)
        normal = (name, stat.S_IFREG, b"test")
        create([normal])
        public.read_zip(path, "test", expected, self.tmp / "ok")
        self.assertEqual((self.tmp / "ok" / name).read_bytes(), b"test")
        for i, entries in enumerate(([], [normal, ("extra", stat.S_IFREG, b"x")],
                                     [("../other", stat.S_IFREG, b"test")],
                                     [(name, stat.S_IFLNK, b"test")],
                                     [(name, stat.S_IFREG, b"forged")])):
            create(entries)
            with self.subTest(mutation=i), self.assertRaises(ValueError):
                public.read_zip(path, "test", expected, self.tmp / str(i))
        self.assertFalse((self.tmp / "other").exists())

    def test_publication_contract(self):
        files = package.publication()
        self.assertEqual(package.NAME, "PEPSProofs-v1.1")
        self.assertEqual(len([k for k in files if k.startswith("lean/PEPSProofs/LowCorner")]), 57)
        self.assertTrue({"evidence/summary.json", "evidence/core-summary.json",
                         "evidence/worker-logs.sha256", "lean/flagship/CountComparisons.lean",
                         "lean/flagship/rebuild.py", "lean/flagship/Report.lean",
                         "lean/flagship/FlagshipPaper.lean", "lean/flagship/theorem_index.tsv",
                         "evidence/Report.log", "evidence/direct-uses.tsv",
                         "GENERATED.sha256", *package.MAPS} <= files.keys())
        self.assertFalse(any(k.endswith((".tex", ".bbl", ".bib", ".zip", ".pyc", ".pdf"))
                             or ".lake/" in k for k in files))
        self.assertEqual(len(common.read_hashes(common.ROOT / "GENERATED.sha256")), 2170)

    def test_reject_wrong_document_line(self):
        for path in ("README.md", "PROOF_PATHS.md", "lean/release/README.md", "lean/MAIN_THEOREMS.md",
                     "lean/THIRD_PARTY.md"):
            f = self.tmp / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text("Title\n")
        intro = self.tmp / "README.md"
        intro.write_text("[valid](lean/MAIN_THEOREMS.md#L1)")
        package.check_links(self.tmp)
        for target in ("lean/MAIN_THEOREMS.md#L2", "missing.txt", "../outside.txt"):
            intro.write_text(f"[broken]({target})")
            with self.assertRaises(ValueError):
                package.check_links(self.tmp)


if __name__ == "__main__":
    unittest.main()
