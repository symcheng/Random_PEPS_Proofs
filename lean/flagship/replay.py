"""Prepare or check a flagship audit on top of the pinned v1.0 proof objects."""

from __future__ import annotations

import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "release"))
import audit
import common as c
from common import require, sha
import paper
import refinements
import routes

VERSION = "1.1"
SUMMARY_SHA256 = "4c8dded7571ca13da5c523030564ca1957a22aba3ee679ecb2f8924eacf0831a"
LOG_SET = "8ff8732857329ee444624930717b5d286e8fa2df9348faa34128a3f921b7c82a"
INDEX = HERE / "theorem_index.tsv"
INDEX_SHA256 = "194e60434175ab00d8fcfd7bf3a4e918a360985a3f3edb152c4b93c71901d444"
STATEMENTS_SHA256 = "59ce0064f9e604d9f2d15edf70d2a100535f1abb7092284bb6182125d48662f8"
LOW = "fd:thm:lowcorner"
OBS = "ext:thm:fullobservables"
NEW = {LOW: "PEPSProofs.Flagship.Paper.lowCorner", OBS: "PEPSProofs.Flagship.Paper.fullObservables"}
BASE = {
    "joint/paper/Report.log": "ee1f116b7458d4e668e034104e4f605f61d6e688c222f9e757d3daf0206aad9e",
    "joint/Paths.log": "3df3a254146c7853d0b7ed6277a5b76b6f9be5d6dbe35ec8d9e8f180ccd9d80b",
    "refinements/Paths.log": "a71791da502ebbce7e66d49cb7bb1ee00c1ad881e5898a69b36a20d138814059",
    "joint/paper/Parameter105.log": "24fbba29b621770ff35810018a53bf459cbc59ee1d457462408b0b6de5ec9dc1",
    "joint/project.sha256": "f778b59e1b39805a62d04e357026579d9d4869fa087d2968ffb21eca995ab7e2",
    "joint/stars.sha256": "c10f827a8f4709600d159c67d2dd117f2fe92a1ac01db85f4a60cb495a453970",
    "joint/modules.txt": "bd405b38f9564a3148d7961980425926c1d0f56a261830f21961609410e4d1b2",
    "joint/InventoryRun.lean": "eaec994915d2bf8baeab31404c23f09befbd98ec4f6ec52c54daaf320782c097",
    "joint/tools.sha256": "0bf2c94a7d16afb0b54898f5f9022e6eb0e19b3dd280e3a2c65d5e0717087501",
    "joint/paper/theorems.tsv": "48927583cfae48e471619956d948a2ab655286088f389431c18035aa7483d9a7",
    "joint/paper/parameters.tsv": "20d0b035abe9f7256595d5aa25ede60726e5306c6de3319359b741c61964f3ed",
    "refinements/inventory.tsv": "d11c90ee917fc8a2c2d68a980fd0ce1ea57ac987c4cf76d026d31f8b0c674fd2",
    "refinements/theorems.tsv": "f24a20811e6761482cd9577126730c52a320fc18ac447214dc0da07a61b6cf03",
}


def blocks(source):
    body = re.sub(r"(?<!\\)%[^\n]*", "", source).split(r"\appendix", 1)[0]
    items = re.findall(r"\\begin\{theorem\}(.*?)\\end\{theorem\}", body, re.S)
    require(len(items) == body.count(r"\begin{theorem}") == body.count(r"\end{theorem}"),
            "Unmatched main theorem environment")
    result = {}
    for item in items:
        match = re.search(r"\\label\{([^}]+)\}", item)
        require(match and match[1] not in result, "Missing or repeated label")
        # The typesetting pass added nonbreaking spaces and one short mbox.
        text = item.replace("~", " ").replace(r"\mbox{$D\ge2$}", r"$D\ge2$")
        result[match[1]] = " ".join(text.split())
    return result


def index():
    """Check the public line index against the exact reviewed statement list."""
    require(sha(INDEX) == INDEX_SHA256 and sha(HERE / "statements.sha256.tsv") == STATEMENTS_SHA256,
            "Changed flagship index or normalized statement fingerprints")
    positions = {}
    last = 0
    for row in c.rows(INDEX):
        label, first, end = row["label"], int(row["first"]), int(row["last"])
        require(row["section"] == "main" and label not in positions and last < first <= end,
                "Invalid main theorem range")
        positions[label] = (first, end)
        last = end
    keys = [r.split("\t")[0] for r in (HERE / "statements.sha256.tsv").read_text(encoding="utf-8").splitlines()]
    require(list(positions) == keys and len(keys) == 15, "Statement order changed")
    return positions


def check_statements(source):
    """Optional check for a reader who already has the reference TeX."""
    statements = blocks(source)
    reviewed = "".join(f"{k}\t{hashlib.sha256(v.encode()).hexdigest()}\n" for k, v in statements.items())
    require(reviewed == (HERE / "statements.sha256.tsv").read_text(encoding="utf-8"),
            "The manuscript statements changed. Recheck the correspondence.")


def main_map():
    """Retain the reviewed v1.0 labels except for the two documented changes."""
    old = c.main_map()
    current = index()
    require([k for k in current if k != LOW] == list(old) and list(current)[3] == LOW,
            "Unexpected change to theorem labels")
    require(old[OBS][0] == "PEPSProofs.FrontierFive.fullObservables", "Missing old observable theorem")
    old[OBS] = (NEW[OBS], *old[OBS][1:])
    old[LOW] = (NEW[LOW],)
    return {k: old[k] for k in current}


def mapping():
    groups = main_map()
    entries = {n: k for k, names in groups.items() for n in names}
    require(len(entries) == sum(map(len, groups.values())) == 67 and len(set(entries.values())) == 15,
            "Wrong flagship entry set")
    return entries


def prepare(evidence, out):
    for name, value in BASE.items():
        require(sha(evidence / name) == value, "Changed v1.0 evidence: " + name)
    manifest = c.TOOLS / "inputs.sha256"
    require(sha(manifest) == c.INPUTS_DIGEST, "Unexpected v1.0 input list")
    for name, value in c.read_hashes(manifest).items():
        if name.endswith(".lean") or name in ("lean/lake-manifest.json", "lean/lean-toolchain",
                                               "lean/lakefile.toml"):
            require(sha(c.ROOT / name) == value, "Legacy Lean input changed: " + name)
            if name.endswith(".lean"):
                c.scan_code((c.ROOT / name).read_text(encoding="utf-8"), name)
    for name, value in c.read_hashes(evidence / "joint/tools.sha256").items():
        if name.endswith(".lean"):
            require(sha(c.LEAN / name) == value, "Legacy evidence source changed: " + name)
    main = mapping()
    supporting = refinements.names()
    require(main.keys().isdisjoint(supporting), "Duplicate theorem roots")
    out.mkdir()
    (out / "PEPSProofs").mkdir()
    sources = {p.name: p for p in (c.LEAN / "PEPSProofs").glob("LowCorner*.lean")}
    require(len(sources) == 57, "Wrong low-dimensional source set")
    for name, path in sorted(sources.items()):
        shutil.copyfile(path, out / "PEPSProofs" / name)
    for stem in refinements.MODULES:
        shutil.copyfile(refinements.source(stem), out / (stem + ".lean"))
    for name in ("Inventory.lean", "Paths.lean"):
        shutil.copyfile(c.TOOLS / name, out / name)
    for name in ("worker.py", "ir.sha256", "FlagshipResults.lean",
                 "FlagshipPaper.lean", "statements.sha256.tsv"):
        shutil.copyfile(HERE / name, out / name)
    for name in ("project.sha256", "stars.sha256"):
        shutil.copyfile(evidence / "joint" / name, out / name)
    (out / "Parameter105.lean").write_text(paper.parameter_source(), encoding="utf-8")
    driver = (HERE / "AuditAll.lean").read_text(encoding="utf-8")
    prefix = refinements.review_source(evidence).partition("\nset_option maxHeartbeats")[0]
    require(driver.startswith(prefix + "import FlagshipPaper\n"), "Missing core audit imports")
    (out / "AuditAll.lean").write_text(driver, encoding="utf-8")
    (out / "roots.txt").write_text("".join(n + "\n" for n in [*main, *supporting]), encoding="utf-8")
    files = {".".join(p.relative_to(out).with_suffix("").parts): p for p in sorted(out.rglob("*.lean"))}
    plan = {}
    for name, file in files.items():
        text = file.read_text(encoding="utf-8")
        c.scan_code(text, name)
        plan[name] = sorted(set(c.IMPORT.findall(text)).intersection(files))
    modules = set(refinements.modules(evidence)) | (files.keys() - {"Inventory", "Paths", "Parameter105", "AuditAll"})
    require(len(modules) == 4303, "Wrong inventory size")
    (out / "plan.json").write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    (out / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)), encoding="utf-8")
    c.write_hashes(out / "sources.sha256", {f.relative_to(out).as_posix(): sha(f)
                                           for f in out.rglob("*") if f.is_file()})

def read_audit(raw, modules, roots):
    paper.check_result(raw)
    entries, sep, tail = raw.partition("PEPS_MODULE\t")
    inventory, sep2, paths = (sep + tail).partition("PEPS_LINK\t")
    require(sep and sep2, "Missing inventory or reference paths")
    axioms = {}
    for line in entries.splitlines():
        tag, name, value = line.split("\t")
        require(tag == "PEPS_ENTRY" and name not in axioms, "Unexpected or repeated theorem entry")
        require(value.startswith("#["), "Expected Lean array syntax")
        axioms[name] = c.parse_axioms(value[1:])
    require(list(axioms) == roots, "Missing, unordered or extra theorem entries")
    counts = audit.validate_inventory(inventory, modules)
    trees, totals = routes.read_paths(sep2 + paths, modules, roots)
    return axioms, counts, inventory, trees, totals


def validate_paths(trees, modules):
    def reached(name):
        return {v[2] for v in trees[name].values()}

    low = reached(NEW[LOW])
    full = reached(NEW[OBS])
    required = {mod for mod in modules if mod.startswith("PEPSProofs.LowCorner")}
    missing = required - (low & full)
    require(len(required) == 57 and not missing, "Missing low-dimensional references: " + str(sorted(missing)))
    require("CostBounds" in low & full, "No polynomial cost proof")
    core = {"PEPSProofs.LowCorner." + name for name in
            ("active_contact", "checkGrade_eq", "charge_weighted", "error_resampling",
             "mixed_haar_inverse", "row_bounds")}
    core.add("PEPSProofs.FrontierFive.fullObservables_fixedExteriorDecay")
    for root in NEW.values():
        theorems = {n for n, data in trees[root].items() if data[3] == "theorem"}
        require(core <= theorems, f"Missing theorem witnesses for {root}: {sorted(core - theorems)}")
    checker = reached("PEPSProofs.ReadoutBorn.checkerboard_joint_paper")
    for part in c.SPIN_DIRS:
        require(any(m.startswith("PEPSProofs." + part + ".") for m in checker), "Unused " + part)
    require("PEPSProofs.CheckerboardSevenPolygonCertificate" in checker, "Missing D=7 polygon proof")
    for case in c.star.STARS.values():
        require(any(m.startswith(case.prefix + "Witness") for m in checker), "Unused " + case.prefix)


def compare_logs(folder, evidence):
    """Require the exact archived worker outputs, including zero-byte diagnostics."""
    manifest = evidence / "worker-logs.sha256"
    runs = c.rows(evidence / "runs.tsv")
    require(sha(manifest) == LOG_SET and len(runs) == 4 and all(
        row["logs_sha256"] == LOG_SET for row in runs), "Different per-run log receipts")
    expected = c.checked_files(folder.resolve(), manifest)
    require(len(expected) == 73 and set(expected) == {
        f.name for f in folder.iterdir() if f.name != ".DS_Store"},
        "Expected 71 Lean logs, build.json and compiled.sha256")


def collect(evidence, job, logs, result):
    compare_logs(logs, evidence)
    plan = json.loads((job / "plan.json").read_text(encoding="utf-8"))
    supporting = refinements.names()
    log_names = {p.stem for p in logs.glob("*.log")}
    require(log_names == set(plan), "Incomplete or unexpected logs")
    for stem in plan:
        if stem in ("AuditAll", "Parameter105"):
            continue
        text = (logs / (stem + ".log")).read_text(encoding="utf-8")
        if stem in supporting.values():
            refinements.check_log(stem, text)
        else:
            require(not text.strip(), "Unexpected compiler diagnostics: " + stem)
    build = json.loads((logs / "build.json").read_text(encoding="utf-8"))
    return summarize(evidence, job, result, build, logs / "compiled.sha256",
                     (logs / "AuditAll.log").read_text(encoding="utf-8"), logs / "Parameter105.log")


def summarize(evidence, job, result, build, compiled, raw, parameter_log):
    main = mapping()
    supporting = refinements.names()
    plan = json.loads((job / "plan.json").read_text(encoding="utf-8"))
    outputs = {n.replace(".", "/") + ".olean" for n in plan if n not in ("AuditAll", "Parameter105")}
    require(sha(job / "sources.sha256") == build["sources_sha256"] and
            sha(compiled) == build["compiled_sha256"] and
            set(c.read_hashes(compiled)) == outputs and build["commands"] == len(plan),
            "Wrong source, compiled module list or command count")
    require("version 4.36.0-rc1," in build["lean"] and
            "c9afcddf514a6772bd4d649f7cfc04eff0b9f15e" in build["lean"], "Different Lean")
    instances = paper.read_parameters(parameter_log.read_text(encoding="utf-8"))
    expected = [(int(r["D"]), int(r["p"]), r["axioms"])
                for r in c.rows(evidence / "joint/paper/parameters.tsv")]
    require(instances == expected, "Different checkerboard instances")
    modules = set((job / "modules.txt").read_text(encoding="utf-8").splitlines())
    roots = [*main, *supporting]
    axioms, counts, inventory, trees, totals = read_audit(raw, modules, roots)
    base = (evidence / "refinements/inventory.tsv").read_text(encoding="utf-8").splitlines()[:-1]
    require(set(base) <= set(inventory.splitlines()), "Changed v1.0 module counts")
    for table in ("joint/paper/theorems.tsv", "refinements/theorems.tsv"):
        for row in c.rows(evidence / table):
            n = row["declaration"]
            if n == "PEPSProofs.FrontierFive.fullObservables":
                continue
            require(axioms[n] == row["axioms"] and
                    row.get("label", row.get("module")) == main.get(n, supporting.get(n)),
                    "Changed v1.0 theorem or axiom set: " + n)
    for name, stem in {**supporting, **dict.fromkeys(NEW.values(), "FlagshipPaper")}.items():
        require(trees[name][name][2] == stem, "Wrong owner for " + name)
    validate_paths(trees, modules)
    counts.update(labels=len(set(main.values())), main_entries=len(main),
                  supporting_entries=len(supporting), checkerboard_cases=len(instances))
    result.mkdir()
    c.table(result / "theorems.tsv", ("label", "theorem", "axioms", "declarations", "modules"),
            ((label, name, axioms[name], *totals[name][:2]) for name, label in main.items()))
    coverage = []
    for label in dict.fromkeys(main.values()):
        names = [name for name, group in main.items() if group == label]
        used = {v[2] for n in names for v in trees[n].values()}
        allowed = {ax for n in names if axioms[n] for ax in axioms[n].split(", ")}
        coverage.append((label, len(names), len(used), ", ".join(sorted(allowed))))
    c.table(result / "coverage.tsv", ("label", "audited_entries", "reachable_modules", "axioms"), coverage)
    extra = set(inventory.splitlines()[:-1]) - set(base)
    require(len(extra) == 59, "Missing flagship modules")
    c.table(result / "additional-modules.tsv", ("module", "declarations", "theorems", "private_theorems"),
            (line.split("\t")[1:] for line in sorted(extra)))
    (result / "audit-delta.tsv").write_text(audit_delta(raw, evidence), encoding="utf-8")
    shutil.copyfile(job / "sources.sha256", result / "sources.sha256")
    shutil.copyfile(compiled, result / "compiled.sha256")
    counts.update(build, joint_audit_sha256=hashlib.sha256(raw.encode()).hexdigest(),
                  parameter_audit_sha256=sha(parameter_log))
    (result / "summary.json").write_text(json.dumps(counts, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return counts


def legacy_rows(evidence):
    """The two old runs already contain the reference trees for 125 unchanged roots."""
    base = (evidence / "refinements/inventory.tsv").read_text(encoding="utf-8").splitlines()[:-1]
    modules = {row.split("\t")[1]: row for row in base}
    links = {}
    for part in ("joint", "refinements"):
        for row in (evidence / part / "Paths.log").read_text(encoding="utf-8").splitlines():
            root = row.split("\t")[1]
            links.setdefault(root, []).append(row)
    return modules, links


def audit_delta(raw, evidence):
    """Retain original Lean output for the entries, additions and both new proof trees."""
    modules, links = legacy_rows(evidence)
    keep = []
    for row in raw.splitlines():
        tag, name, _ = row.split("\t", 2)
        if tag == "PEPS_MODULE" and name in modules:
            continue
        if tag in ("PEPS_LINK", "PEPS_REACHED") and name in links:
            continue
        keep.append(row)
    return "".join(line + "\n" for line in keep)


def expand_audit(delta, evidence, job):
    modules, links = legacy_rows(evidence)
    rows = []
    for line in delta.splitlines():
        tag, key, _ = line.split("\t", 2)
        if tag == "PEPS_ENTRY":
            rows.append(line)
        elif tag == "PEPS_MODULE":
            require(key not in modules, "Duplicate module " + key)
            modules[key] = line
        elif tag == "PEPS_TOTAL":
            rows.extend(modules[n] for n in (job / "modules.txt").read_text(encoding="utf-8").splitlines())
            rows.append(line)
        else:
            require(key in NEW.values(), "Unexpected additional root " + key)
            links.setdefault(key, []).append(line)
    for name in (job / "roots.txt").read_text(encoding="utf-8").splitlines():
        rows.extend(links[name])
    return "".join(line + "\n" for line in rows)


def check(evidence, job, folder):
    """Reconstruct and parse the full inventory, axiom records and reference trees offline."""
    require(sha(folder / "summary.json") == SUMMARY_SHA256, "Different joint audit summary")
    summary = json.loads((folder / "summary.json").read_text(encoding="utf-8"))
    require(sha(job / "sources.sha256") == sha(folder / "sources.sha256") == summary["sources_sha256"],
            "Different flagship inputs")
    raw = expand_audit((folder / "audit-delta.tsv").read_text(encoding="utf-8"), evidence, job)
    require(hashlib.sha256(raw.encode()).hexdigest() == summary["joint_audit_sha256"],
            "Combined Lean audit digest mismatch")
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory) / "out"
        fields = ("lean", "sources_sha256", "compiled_sha256", "commands")
        summarize(evidence, job, out, {k: summary[k] for k in fields},
                  folder / "compiled.sha256", raw, evidence / "joint/paper/Parameter105.log")
        for f in out.iterdir():
            require(f.read_bytes() == (folder / f.name).read_bytes(), "Different evidence: " + f.name)
    if folder.resolve() == evidence.resolve() or (folder / "runs.tsv").exists():
        validate_runs(c.rows(folder / "runs.tsv"), summary)
    return summary


def checked_report(evidence):
    """Cross-check the published summary, joint trees and direct dependency report."""
    from flagship import report

    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory) / "input"
        prepare(evidence, job)
        summary = check(evidence, job, evidence)
        modules = set((job / "modules.txt").read_text(encoding="utf-8").splitlines())
        ordered = (job / "roots.txt").read_text(encoding="utf-8").splitlines()
        raw = expand_audit((evidence / "audit-delta.tsv").read_text(encoding="utf-8"), evidence, job)
        axioms, _, _, trees, totals = read_audit(raw, modules, ordered)
        types, edges = report.validated(evidence, axioms, trees, modules, (NEW[LOW], NEW[OBS]))
    return summary, axioms, trees, totals, types, edges


def validate_runs(runs, summary):
    """Check the operational records accompanying this four-run snapshot."""
    seen = set()
    for run in runs:
        start, end = (datetime.strptime(run[k], "%Y-%m-%dT%H:%M:%SZ")
                      for k in ("start_utc", "finish_utc"))
        key = (run["worker"], start)
        require(run["worker"] and key not in seen and start < end and run["exit_code"] == "0",
                "Invalid or repeated worker record")
        require(int(run["commands"]) == summary["commands"] and
                run["joint_audit_sha256"] == summary["joint_audit_sha256"],
                "Worker record disagrees with combined audit")
        seen.add(key)
    require(len(seen) == 4 and len({worker for worker, _ in seen}) == 3 and
            runs[0]["worker"] == runs[-1]["worker"],
            "Expected three workers and an independent control run")


def witness_paths(evidence, job, record, label, module):
    """Find a shortest reference path to a matching module for any flagship label."""
    raw = expand_audit((record / "audit-delta.tsv").read_text(encoding="utf-8"), evidence, job)
    entries = mapping()
    rows = []
    for line in raw.splitlines():
        if line.startswith("PEPS_LINK\t"):
            _, root, _, name, via, owner, _ = line.split("\t")
            if entries.get(root) == label:
                rows.append(dict(label=label, root=root, name=name, via=via, module=owner))
    return routes.witnesses(rows, label, module)


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=c.ROOT / "evidence",
                        help="Path to the published evidence including the archived core")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("compare", help="Check the 15 statement fingerprints against a local manuscript").add_argument("tex", type=Path)
    sub.add_parser("prepare").add_argument("output", type=Path)
    record = sub.add_parser("collect")
    record.add_argument("output", type=Path)
    record.add_argument("logs", type=Path, nargs="+", help="One or more completed worker logs directories")
    sub.add_parser("check").add_argument("record", nargs="?", type=Path, default=c.ROOT / "evidence")
    route = sub.add_parser("route", help="Show reference paths from a theorem label")
    route.add_argument("label")
    route.add_argument("module", help="Case-insensitive substring of a Lean module name")
    route.add_argument("--record", type=Path, default=c.ROOT / "evidence")
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    if args.command == "check" and args.record.resolve() == evidence:
        verified = checked_report(evidence)
        print(json.dumps(verified[0], sort_keys=True, indent=2))
        print(f"Reconciled {len(verified[1])} printed declarations and {len(verified[-1])} direct references.")
        return
    if args.command == "compare":
        check_statements(args.tex.read_text(encoding="utf-8"))
        print("Matched all 15 normalized statements.")
        return
    if args.command == "prepare":
        prepare(evidence, args.output)
        print("Prepared", sha(args.output / "sources.sha256"))
        return
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory) / "input"
        prepare(evidence, job)
        if args.command == "collect":
            for i, logs in enumerate(args.logs):
                out = Path(directory) / str(i)
                collect(evidence, job, logs, out)
                check(evidence, job, out)
                if i:
                    for file in out.iterdir():
                        require(sha(file) == sha(Path(directory) / "0" / file.name),
                                f"Replica {i + 1} differs: {file.name}")
            shutil.copytree(Path(directory) / "0", args.output)
            print(f"{len(args.logs)} worker log set(s) matched the v1.1 archive.")
        summary = check(evidence, job, args.output if args.command == "collect" else args.record)
        if args.command == "route":
            paths = witness_paths(evidence, job, args.record, args.label, args.module)
            if not paths:
                parser.error("No such reference from the given theorem label")
            for (_, mod), path in paths.items():
                print(mod, "  " + "\n    -> ".join(path), sep="\n")
        else:
            print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    try:
        cli()
    except (OSError, ValueError) as error:
        sys.exit(f"Verification failed: {error}")
