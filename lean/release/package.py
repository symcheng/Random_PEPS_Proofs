"""Build or verify the v1.1 source distribution. No network access or Lean run."""

from __future__ import annotations

import argparse
from datetime import datetime
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True

import audit
import checker_audits
from common import (LEAN, ROOT, inputs, read_hashes, require,
                    rows, sha, star, write_hashes)
from flagship.replay import VERSION
from flagship import receipts
import diagram
import material
import paper
import provenance
import refinements
import verify_release as verify

NAME = "PEPSProofs-v" + VERSION
# These are offline tools and documents. Tool hashes for the Lean runs are
# separately fixed by each run's project/tools.sha256 and joint/tools.sha256.
PUBLIC = ("MAIN_THEOREMS.md", "THIRD_PARTY.md", "LICENSE", "release/README.md",
          "release/diagram.py", "release/explorer.html.in", "release/package.py",
          "release/test_package.py", "release/provenance.py", "release/map_render.py",
          *refinements.SOURCE, *("flagship/" + name for name in (
              "AuditAll.lean", "FlagshipResults.lean", "FlagshipPaper.lean", "Report.lean",
              "CountComparisons.lean", "worker.py", "replay.py", "rebuild.py", "report.py",
              "test_flagship.py", "receipts.py", "README.md", "ir.sha256", "statements.sha256.tsv", "theorem_index.tsv")))
FLAGSHIP_RECORDS = {"worker-logs.sha256", "README.md", "Report.log", "CountComparisons.log", "additional-modules.tsv",
                    "audit-delta.tsv", "compiled.sha256", "coverage.tsv", "direct-uses.tsv",
                    "runs.tsv", "sources.sha256", "summary.json", "theorems.tsv"}
ROOT_FILES = {"LICENSE", "CITATION.cff", "README.md", "README.zh-CN.md", "CHANGELOG.md",
              "GENERATED.sha256"}
MAPS = ("DEPENDENCIES.svg", "DEPENDENCIES-zh.svg", "DEPENDENCIES.html",
        "PROOF_PATHS.md", "ENTRY_POINTS.tsv", "SUPPORTING.tsv")
CORE_SUMMARY = {"theorem_labels": 14, "main_entries": 66, "parameter_pairs": 105, "modules": 4236,
           "checkerboard_audits": 358, "source_scan": 4628, "statement_tests": 47,
           "supplemental_theorems": 28}
EXECUTIONS = ("coordinated", "command")


def read(path):
    return path.read_text(encoding="utf-8")


def exact_files(folder, expected):
    actual = {n for n in verify.regular_files(folder) if Path(n).name != ".DS_Store"}
    require(actual == set(expected),
            f"Unexpected or missing files in {folder.name}: {sorted(actual ^ set(expected))[:6]}")


def source_files():
    """An explicit allowlist. Never add a checkout's untracked notes or build products."""
    files = {name: ROOT / name for name in inputs()}
    files.update({"lean/" + name: LEAN / name for name in audit.tool_hashes()})
    files.update({"lean/" + name: LEAN / name for name in PUBLIC})
    require(len(files) == 2504 + 20 + len(PUBLIC), "Source selection drift")
    # Enumerate only the 57 extra proof modules selected by the Lean audit.
    records = read_hashes(ROOT / "evidence/sources.sha256")
    extra = {"lean/" + n: LEAN / n for n in records
             if re.fullmatch(r"PEPSProofs/LowCorner\w*\.lean", n)}
    require(len(extra) == 57 and not set(extra) & set(files), "Wrong flagship proof selection")
    files.update(extra)
    return files


def generated_files(folder):
    spin = material.spin_sources(folder / "lean")
    stars = material.star_sources(folder / "stars")
    paths = {"lean/" + name: f for name, f in spin.items()}
    paths.update({"stars/" + name: f for name, f in stars.items()})
    for family in star.STARS:
        name = family + ".rows"
        paths["stars/" + name] = folder / "stars" / name
    # The pre-generated copy is a source-only reference. Compiled artifacts
    # and auxiliary files produced by fresh local builds have no place here.
    exact_files(folder, paths)
    return paths


def evidence_files():
    base = {"project/" + name for name in (
        "tools.sha256", "objects.sha256", "compilations.tsv", "dependencies.json",
        "lean-version.txt", "Audit.log", "project.json")}
    base.update("project/" + stem + ".log" for stem in audit.GUARDS)
    base.update("project/tests/" + key + ".log" for key in (*audit.EXTRA_CHECKS, "project", "release"))
    base.update("project/checkerboard/" + name for name in (
        "checker-audits.tsv", "checker-axioms.tsv", "checker-edges.tsv", "spin-pairs.tsv", "receipts.tsv"))
    audits, _ = checker_audits.catalog()
    base.update("project/checkerboard/logs/" + checker_audits.log_name(a) for a in audits)
    base.update("joint/" + name for name in (
        "tools.sha256", "project.sha256", "stars.sha256", "star-build.tsv", "tables.tsv",
        "imports.tsv", "InventoryRun.lean", "modules.txt", "roots.txt", "inventory.tsv",
        "Paths.log", "reachability.tsv", "paths.tsv", "source-scan.tsv", "inventory.json"))
    base.update("joint/" + stem + ".log" for stem in audit.JOINT_GUARDS)
    base.update("joint/paper/" + name for name in (
        "Report.lean", "Report.log", "Parameter105.lean", "Parameter105.log",
        "theorems.tsv", "direct-uses.tsv", "parameters.tsv", "statements.md", "coverage.log", "labels.json"))
    return base


def check_shared(evidence):
    """The overlapping schedule compiled the star prerequisites twice."""
    parents = {}
    for link in rows(evidence / "joint/imports.tsv"):
        parents.setdefault(link["module"], []).append(link["imports"])
    todo = ["PEPSProofs." + key for key in star.STAR_IMPORTS]
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(parents.get(name, []))
    require(len(seen) == 81, "Different star prerequisites")
    objects = read_hashes(evidence / "project/objects.sha256")
    shared = {p: h for p, h in objects.items() if p.split(".", 1)[0].replace("/", ".") in seen}
    require(shared == read_hashes(evidence / "shared-base.sha256"), "Shared base mismatch")


def copy_files(files, destination):
    for name, f in sorted(files.items()):
        require(f.is_file() and f.resolve() == f, f"Non-regular input {name}")
        path = destination / name
        require(not path.exists() and not path.is_symlink(), f"Duplicate destination {name}")
        path.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(f, path)


ARTIFACTS = {
    "coordinated": {"prerequisites_repeat": 81, "project_build": 2460, "stars": 1686,
                    "join": 9, "project": 2, "joint": 2, "evidence": 2},
    "command": {"project_build": 2541, "stars": 1695, "project": 2, "joint": 2},
}
STAGES = {"generation", "generation_repeat", "witness_prerequisites",
          "project_setup", "prerequisites_repeat", "audit_inputs",
          "project_build", "stars", "join", "project", "joint", "evidence"}


def timestamp(s):
    t = datetime.fromisoformat(s)
    require(t.tzinfo is not None, "Missing time zone")
    return t


def check_runs(info):
    require(set(info["executions"]) == set(info["artifacts"]) == set(EXECUTIONS),
            "Need both independent schedules")
    require(info["input_manifest"] == provenance.ARCHIVED_INPUTS, "Different snapshot")
    require(info["command"]["jobs"] > 0 and info["command"]["threads"] > 0
            and info["command"]["packages"] == "pinned_external_checkouts", "Invalid replay options")
    require("4.36.0-rc1" in info["software"]["lean"], "Unexpected Lean release")
    sizes = info["disk_KiB"]
    require(set(sizes) == {"external_packages", "project_build", "certificate_build",
                           "audit_evidence", "whole_workspace"}
            and all(type(n) is int and 0 < n <= sizes["whole_workspace"] for n in sizes.values()),
            "Incomplete disk usage record")
    for schedule, steps in info["executions"].items():
        windows = {}
        for step in steps:
            start, end = (timestamp(step[k]) for k in ("start", "finish"))
            require(step["stage"] not in windows and step["exit_code"] == 0 and
                    (end - start).total_seconds() == step["seconds"] >= 0, "Invalid run result")
            windows[step["stage"]] = (start, end)
        one_command = schedule == "command"
        require(set(windows) == ({"replay.py"} if one_command else STAGES), "Missing run stage")
        # A background process may have been waiting for prerequisites. Its
        # launch time alone gives no evidence that two compilations overlapped.
        out = info["artifacts"][schedule]
        require(set(out) == set(ARTIFACTS[schedule]), "Incomplete artifact record")
        first, last = {}, {}
        for key, item in out.items():
            lo, hi = windows["replay.py" if one_command else key]
            first[key], last[key] = timestamp(item["first"]), timestamp(item["last"])
            require(item["files"] == ARTIFACTS[schedule][key]
                    and lo <= first[key] <= last[key] <= hi, f"Invalid artifacts for {key}")
        require(last["project_build"] <= first["project"] and last["stars"] <= first["joint"],
                "Audit before object creation")
        if one_command:
            require(last["project"] <= first["stars"], "Incorrect replay order")
        else:
            require(last["prerequisites_repeat"] <= first["project_build"] and
                    max(first["project_build"], first["stars"]) < min(last["project_build"], last["stars"]),
                    "Missing compilation overlap")
            require(max(windows[k][1] for k in ("project_build", "stars", "generation_repeat"))
                    <= first["join"] and windows["join"][1] <= first["joint"]
                    and max(windows[k][1] for k in ("joint", "project")) <= first["evidence"],
                    "Invalid join or final evidence order")


def check_parameter_log(raw):
    """Reject extra lines, including any truncated repeat after the summary."""
    lines = raw.splitlines()
    require(len(lines) == 106 and lines[-1] == "Checked 105 distinct checkerboard paper instances",
            "Unexpected parameter log length or ending")
    require(all(line.startswith("PEPSProofs.ReadoutBorn.ParameterAudit.case_") for line in lines[:-1]),
            "Malformed parameter record")
    paper.read_parameters(raw)


def supporting_files():
    return {"refinements/" + name for name in (*refinements.FILES, "run.json")}


def check_support_run(stamp, data, runs, schedule):
    record = json.loads(read(stamp))
    start, end = (timestamp(record[k]) for k in ("start", "finish"))
    prior = max(timestamp(step["finish"]) for step in runs["executions"][schedule])
    require(prior <= start <= end, "Supporting results precede the completed core replay")
    require(record == {"start": record["start"], "finish": record["finish"],
                       "inputs_sha256": sha(data / "inputs.sha256"),
                       "objects_sha256": sha(data / "objects.sha256"),
                       "summary_sha256": sha(data / "summary.json")},
            "Different inputs or proof receipts in supporting run")


def check_extended_inventory(core, extended):
    """Check row-by-row preservation and the named theorem floor in each module."""
    def module_rows(text):
        lines = text.splitlines()
        require(lines and lines[-1].startswith("PEPS_TOTAL\t") and
                all(s.startswith("PEPS_MODULE\t") for s in lines[:-1]),
                "Inventory must end with exactly one total")
        return {s.split("\t")[1]: s for s in lines[:-1]}

    before, after = module_rows(core), module_rows(extended)
    require(not set(refinements.MODULES).intersection(before), "Support module in core inventory")
    audit.validate_inventory(core, before)
    audit.validate_inventory(extended, set(before).union(refinements.MODULES))
    require(all(after[name] == row for name, row in before.items()),
            "Different core declaration counts")
    owners = list(refinements.names().values())
    for stem in refinements.MODULES:
        require(int(after[stem].split("\t")[3]) >= owners.count(stem),
                "Fewer theorems than named results in " + stem)


def supporting_summary(folder):
    data = folder / "refinements"
    counts = refinements.validate(data, folder)
    check_extended_inventory(read(folder / "joint/inventory.tsv"), read(data / "inventory.tsv"))
    return counts


def check_support(folder, info):
    data = folder / "refinements"
    counts = supporting_summary(folder)
    for schedule in EXECUTIONS:
        stamp = Path("refinements/run.json")
        if schedule == "coordinated":
            stamp = Path("coordinated") / stamp
        check_support_run(folder / stamp, data, info, schedule)
    return counts


def compare_files(base, other, hashes):
    """Every proof, dependency and object receipt must agree. Timings may vary."""
    changed = {name for name, h in hashes.items() if sha(base / name) != h}
    for name in changed:
        if name == "refinements/run.json":
            # Each run has its own timestamps, checked against its own core build.
            continue
        require(name in {"project/tests/project.log", "project/tests/release.log"},
                "Independent proof receipts differ in " + name)
        def stable(folder):
            return re.sub(r"^(Ran [0-9]+ tests in )([0-9.]+)s$", r"\1<time>s",
                          read(folder / name), flags=re.M)
        require(stable(base) == stable(other), "Test logs differ beyond timing")
    return changed


def distinct_runs(changed):
    require("refinements/run.json" in changed, "Expected two independent supporting run records")


def check_receipts(folder):
    base = evidence_files() | supporting_files()
    hashes = read_hashes(folder / "coordinated.sha256")
    require(set(hashes) == base, "Missing second-run evidence")
    changed = compare_files(folder, folder / "coordinated", hashes)
    distinct_runs(changed)
    expected = (base | {"coordinated.sha256", "core-summary.json", "shared-base.sha256", "runs.json"}
                | {"coordinated/" + name for name in changed} | FLAGSHIP_RECORDS)
    exact_files(folder, expected)
    for name in changed:
        require(sha(folder / "coordinated" / name) == hashes[name], "Wrong second-run receipt")
    check_shared(folder)
    check_parameter_log(read(folder / "joint/paper/Parameter105.log"))
    info = json.loads(read(folder / "runs.json"))
    check_runs(info)
    require(info["software"]["lean"] == read(folder / "project/lean-version.txt").strip(),
            "Lean version differs between records")
    return expected, info


def check_evidence(folder, generated=None):
    """Recheck both core runs, optionally including all regenerated numerical inputs."""
    _, info = check_receipts(folder)
    if generated is None:
        verify.check_tools(folder, archived=True)
        verify.check_test_logs(folder / "project/tests")
        checker_audits.verify(folder / "project/checkerboard")
        with tempfile.TemporaryDirectory() as tmp:
            verify.check_paper(folder / "joint/paper", Path(tmp))
    else:
        generated_files(generated)
        summary = verify.verify_evidence(folder, generated / "lean", generated / "stars", archived=True)
        require(summary == json.loads(read(folder / "core-summary.json")) and
                all(summary[k] == v for k, v in CORE_SUMMARY.items()), "Core summary mismatch")
    return check_support(folder, info)


def publication():
    """Files shared by the source checkout and ZIP, apart from the hash bootstrap."""
    evidence = ROOT / "evidence"
    expected, _ = check_receipts(evidence)
    files = source_files()
    files.update({"evidence/" + k: evidence / k for k in expected})
    files.update({k: ROOT / k for k in ROOT_FILES | set(MAPS)})
    require(len({k.casefold() for k in files}) == len(files), "Case-insensitive name collision")
    require((ROOT / "LICENSE").read_bytes() == (LEAN / "LICENSE").read_bytes(), "License mismatch")
    return files


def check_links(root):
    targets = ["README.md", "PROOF_PATHS.md", "lean/release/README.md",
               "lean/MAIN_THEOREMS.md", "lean/THIRD_PARTY.md"]
    for extra in ("README.zh-CN.md", "lean/flagship/README.md", "evidence/README.md", "CHANGELOG.md"):
        if (root / extra).is_file():
            targets.append(extra)
    for name in targets:
        f = root / name
        for link in re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", read(f)):
            if link.startswith("https://"):
                continue
            rel, _, fragment = link.partition("#")
            path = (f.parent / rel).resolve() if rel else f.resolve()
            require(root in path.parents and path.is_file(), f"Missing local link in {name}: {link}")
            if fragment:
                if path.suffix == ".md" and not fragment.startswith("L"):
                    headers = re.findall(r"^#+ (.+)$", read(path), flags=re.M)
                    require(fragment in {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                                         for h in headers}, "Missing heading: " + link)
                    continue
                m = re.fullmatch(r"L([0-9]+)(?:-L([0-9]+))?", fragment)
                require(m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= len(read(path).splitlines()),
                        f"Invalid line reference in {name}: {link}")


def public_tree(root):
    """Require exact agreement between all six generated files and the checked evidence."""
    check_links(root)
    receipts.reconstruct(root / "evidence")
    with tempfile.TemporaryDirectory() as scratch:
        diagram.write(root / "evidence", Path(scratch))
        for name in MAPS:
            require(sha(root / name) == sha(Path(scratch) / name), f"Unverified diagram {name}")


def check():
    subprocess.run([sys.executable, "-B", str(ROOT / "verify.py")], cwd=ROOT, check=True)


def make_tree(out):
    files = publication()
    files.update({n: ROOT / n for n in ("SHA256SUMS", "verify.py")})
    files.update({"generated/" + k: v for k, v in generated_files(ROOT / "generated").items()})
    out.mkdir()
    copy_files(files, out)
    exact_files(out, files)
    subprocess.run([sys.executable, "-B", "verify.py"], cwd=out, check=True)


def write_zip(root, dest):
    """Sorted files with fixed timestamps, mode bits and a single archive root."""
    stamp = diagram.MAP_DATE.timetuple()[:6]
    with zipfile.ZipFile(dest, "x", compression=zipfile.ZIP_DEFLATED) as handle:
        for name in sorted(verify.regular_files(root)):
            item = zipfile.ZipInfo(NAME + "/" + name, date_time=stamp)
            item.compress_type = zipfile.ZIP_DEFLATED
            item.create_system = 3
            item.external_attr = (stat.S_IFREG | 0o644) << 16
            with handle.open(item, "w") as zf, (root / name).open("rb") as src:
                shutil.copyfileobj(src, zf, 1024 * 1024)
    with zipfile.ZipFile(dest) as handle:
        require(handle.testzip() is None, "ZIP CRC check failed")


def pack(destination):
    require(destination != ROOT and ROOT not in destination.parents, "Choose a new external directory")
    check()
    destination.mkdir()
    with tempfile.TemporaryDirectory(dir=destination) as tmp:
        work = Path(tmp)
        folder, archive = work / NAME, work / (NAME + ".zip")
        make_tree(folder)
        write_zip(folder, archive)
        h = sha(archive)
        folder.rename(destination / NAME)
        archive.rename(destination / archive.name)
        write_hashes(destination / (archive.name + ".sha256"), {archive.name: h})
        print(f"{h}  {archive.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True, dest="action")
    actions.add_parser("check", help="check a full Git checkout or the extracted package offline")
    build = actions.add_parser("pack", help="recreate the ZIP and folder in a new directory")
    build.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.action == "check":
        check()
    else:
        pack(args.destination.resolve())


if __name__ == "__main__":
    main()
