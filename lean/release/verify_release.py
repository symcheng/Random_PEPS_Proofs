"""Check the extracted v1.0 distribution offline. This does not execute Lean."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True

import audit
import checker_audits
from common import (LEAN, ROOT, TOOLS, checked_files, coverage, inputs, main_map, read_hashes,
                    require, rows, sha, table)
import material
import paper
import routes


def text(f):
    return f.read_text(encoding="utf-8")


def compare_files(built, saved):
    for f in built.iterdir():
        require(f.read_bytes() == (saved / f.name).read_bytes(), f"Evidence differs in {f.name}")


def regular_files(root):
    files = set()
    for f in root.rglob("*"):
        rel = f.relative_to(root).as_posix()
        require(not f.is_symlink(), f"Symlink {rel}")
        if f.is_dir():
            continue
        require(f.is_file(), f"Unsupported file {rel}")
        files.add(rel)
    return files


def verify_tree(root):
    manifest = checked_files(root, root / "SHA256SUMS")
    actual = regular_files(root)
    require(set(manifest) | {"SHA256SUMS"} == actual and "SHA256SUMS" not in manifest,
            "Unlisted or missing files. Verify an unmodified extraction.")
    require(len({name.casefold() for name in actual}) == len(actual), "Case-insensitive path collision")
    require(not any(name.endswith((".olean", ".ir", ".private", ".server", ".pyc", ".so", ".dylib"))
                    or set(name.split("/")) & {".lake", ".git", "__pycache__"} for name in actual),
            "Unexpected compiled or cached material")
    require((root / "LICENSE").read_bytes() == (root / "lean/LICENSE").read_bytes(),
            "License copies differ")
    return len(manifest)


def check_tools(evidence, *, archived=False):
    # Only the saved publication records predate the label index.
    # Replay and supporting-proof workers must use their own live tools.
    if archived:
        from provenance import check_archived_tools
        check_archived_tools(evidence, audit.tool_hashes())
        return
    for stage in ("project", "joint"):
        record = evidence / stage / "tools.sha256"
        require(checked_files(LEAN, record) == audit.tool_hashes(),
                f"Unexpected audit tooling for {stage}")


def check_test_logs(tests):
    for name in audit.EXTRA_CHECKS:
        raw = text(tests / (name + ".log"))
        require(raw.strip() and "Traceback" not in raw, f"Missing numeric check {name}")
    for key, count in (("project", 37), ("release", 20)):
        raw = text(tests / (key + ".log"))
        require(re.search(rf"^Ran {count} tests? in [\d.]+s$", raw, re.M)
                and raw.rstrip().endswith("\nOK"), f"Missing {key} unit tests")


def check_project(out, proj, tmp):
    tools = json.loads(text(LEAN / "lake-manifest.json"))
    pins = {dep["name"]: dep["rev"] for dep in tools["packages"]}
    require(len(pins) == 14 and pins == json.loads(text(out / "dependencies.json")),
            "Unexpected Lake package revisions")
    require("4.36.0-rc1" in text(out / "lean-version.txt"), "Wrong toolchain")
    objects = read_hashes(out / "objects.sha256")
    audit.check_objects(objects, proj)
    file = tmp / "compilations.tsv"
    table(file, ("module", "source_sha256", "olean_sha256"),
          ((n, sha(f), objects[n.replace(".", "/") + ".olean"]) for n, f in sorted(proj.items())))
    require(file.read_bytes() == (out / file.name).read_bytes(), "Wrong project object provenance")
    raw = text(out / "Audit.log").strip()
    m = re.fullmatch(r"Checked axioms for ([1-9]\d*) PEPSProofs theorem declarations", raw)
    require(m, "Incomplete default import audit")
    examples = len(re.findall(r"^example\b", text(TOOLS / "Contracts.lean"), re.M))
    expected = {"modules": len(proj), "contracts": examples, "audits": 358,
                "additional_theorems": sum(map(len, audit.SUPPLEMENTS.values())),
                "default_import_theorems": int(m[1])}
    require(examples == audit.CONTRACTS and json.loads(text(out / "project.json")) == expected,
            "Audit result disagrees with number of contracts, modules or theorem declarations")
    for stem in audit.GUARDS:
        audit.check_guard(stem, text(out / f"{stem}.log"))
    check_test_logs(out / "tests")
    checker_audits.verify(out / "checkerboard")
    return objects


def check_paper(out, tmp):
    for stem, source in (("Report", paper.report_source()), ("Parameter105", paper.parameter_source())):
        require(text(out / f"{stem}.lean") == source, f"Wrong audit driver {stem}")
    data = tmp / "paper"
    data.mkdir()
    counts = paper.write_tables(data, text(out / "Report.log"), text(out / "Parameter105.log"))
    (data / "labels.json").write_text(
        json.dumps(main_map(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    compare_files(data, out)
    main, appendix = coverage.theorem_labels()
    reviewed = {**coverage.REVIEWED, coverage.CHECKERBOARD_LABEL: coverage.CHECKERBOARD_DECLARATIONS,
                **coverage.APPENDIX_REUSE}
    count = len({name for group in reviewed.values() for name in group})
    report = io.StringIO()
    with redirect_stdout(report):
        print("Checked 105 distinct checkerboard paper instances")
        print("Checked appendix reuse: two full theorems and two sampling clauses")
        coverage.print_report(reviewed, main, appendix, count)
    require(report.getvalue() == text(out / "coverage.log"), "Unexpected combined coverage report")
    return counts


def check_stars(cert, objects, out):
    """Match every recorded object hash and check the compilation dependency order."""
    audit.check_objects(objects, cert)
    done = set()
    order = rows(out / "star-build.tsv")
    require(len(order) == len(cert) == 1695, "Incomplete star compilation log")
    for i, record in enumerate(order, 1):
        name = record["module"]
        require(record["ordinal"] == str(i) and name in cert and name not in done,
                "Unknown or duplicate star module")
        require(record["source_sha256"] == sha(cert[name])
                and record["olean_sha256"] == objects[name + ".olean"],
                f"Wrong star compilation receipt for {name}")
        refs = set(material.IMPORT.findall(text(cert[name]))).intersection(cert)
        require(refs <= done, f"Premature star compilation for {name}")
        done.add(name)
    require(order[-1]["module"] == "ThroughSeven", "Missing final checkerboard theorem")


def check_joint(out, inputs_map, spin, stars, proj, cert, work, objects, tmp):
    require(objects == read_hashes(out / "project.sha256"), "The two audits used different objects")
    check_stars(cert, read_hashes(out / "stars.sha256"), out)
    refs = material.dependencies({**proj, **cert})
    require(text(out / "modules.txt") == "".join(n + "\n" for n in sorted(refs)), "Wrong module list")
    require(text(out / "InventoryRun.lean") == material.inventory_source(refs), "Wrong module driver")
    require(text(out / "roots.txt") == routes.root_names(), "Wrong dependency path roots")
    counts = audit.validate_inventory(text(out / "inventory.tsv"), refs)
    require(counts == json.loads(text(out / "inventory.json")), "Wrong declaration totals")
    for stem in audit.JOINT_GUARDS:
        audit.check_guard(stem, text(out / f"{stem}.log"))
    tables = tmp / "joint"
    tables.mkdir()
    table(tables / "tables.tsv", ("star", "rows", "rows_sha256", "modules", "lean_sha256"),
          material.star_table(work))
    table(tables / "imports.tsv", ("module", "imports"), ((k, dep) for k in sorted(refs) for dep in refs[k]))
    routes.write_paths(tables, text(out / "Paths.log"), refs, out / "paper/direct-uses.tsv")
    reports = list(out.rglob("*.lean"))
    require(len(reports) == 3, "Unexpected audit report source")
    material.scan(tables, inputs_map, spin, stars, {f.name: f for f in reports})
    compare_files(tables, out)
    return counts, len(rows(out / "source-scan.tsv"))


def verify_evidence(evidence, project_source, work, *, archived=False):
    data = inputs()
    spin = material.spin_sources(project_source)
    stars = material.star_sources(work)
    proj, cert = material.modules(data, spin, stars)
    check_tools(evidence, archived=archived)
    with tempfile.TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        project = evidence / "project"
        joint = evidence / "joint"
        objects = check_project(project, proj, tmp)
        main, edges, params = check_paper(joint / "paper", tmp)
        stats, scan = check_joint(joint, data, spin, stars, proj, cert, work, objects, tmp)
    return {**stats, "source_scan": scan, "theorem_labels": len(main_map()), "main_entries": main,
            "direct_uses": edges, "parameter_pairs": params, "checkerboard_audits": 358,
            "statement_tests": audit.CONTRACTS,
            "supplemental_theorems": sum(map(len, [*audit.SUPPLEMENTS.values(), *audit.JOINT_GUARDS.values()]))}


def main():
    n = verify_tree(ROOT)
    print("Files matching SHA256SUMS:", n)
    summary = verify_evidence(ROOT / "evidence", ROOT / "generated/lean", ROOT / "generated/stars",
                              archived=True)
    print(json.dumps(summary, sort_keys=True, indent=2))
    print("Archived evidence is internally consistent. Use replay.py for a new Lean run.")


if __name__ == "__main__":
    main()
