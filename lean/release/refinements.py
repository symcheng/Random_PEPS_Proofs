"""Check the supporting results on a completed, fresh v1.0 core replay."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import audit
from common import (LEAN, TOOLS, inputs, parse_axioms, read_hashes, require, sha,
                    source_scan, table, write_hashes)
import replay
import routes
import verify_release as verify

HERE = Path(__file__).resolve().parent
EXTRA = {
    "SparseRates": ("ReadoutBorn.SparseRates", (
        "interval", "round_up", "compare_rate", "compare_budgets", "parameters",
        "decay", "success_event", "sparse_real", "small_real", "empty")),
    "Registers": ("Circuit.Registers", (
        "quotient_run", "divide_run", "Op.correct", "execute_correct", "eval_append_data",
        "Covers.retain", "Covers.union", "Compiles.thenKeep", "Compiles.inputs",
        "Compiles.outputs", "Compiles.both", "Compiles.binary", "Compiles.constant", "compiles",
        "Compiles.realize", "inputs_ready", "program", "estimator", "draw_program", "policy",
        "Implements.run", "sampler")),
}
CHECKED = {**audit.SUPPLEMENTS, **audit.JOINT_GUARDS}
MODULES = ("Contracts", *CHECKED, *EXTRA)
FILES = {"inputs.sha256", "objects.sha256", "Review.lean", "modules.txt", "roots.txt",
         "source-scan.tsv", "inventory.tsv", "Paths.log", "paths.tsv", "reachability.tsv",
         "theorems.tsv", "summary.json", *(stem + ".log" for stem in EXTRA)}
SOURCE = ("release/refinements.py", *("release/refinements/" + n + ".lean" for n in EXTRA))


def names():
    result = {"PEPSProofs." + n: stem for stem, entries in CHECKED.items() for n in entries}
    for stem, (namespace, entries) in EXTRA.items():
        result.update({"PEPSProofs." + namespace + "." + n: stem for n in entries})
    require(len(result) == 60, "Incorrect supporting theorem count")
    return result


def source(stem):
    return (HERE / "refinements" if stem in EXTRA else TOOLS) / (stem + ".lean")


def check_log(stem, raw):
    expected = [n for n, owner in names().items() if owner == stem]
    code = source(stem).read_text(encoding="utf-8")
    require(re.findall(r"^#print axioms (\S+)$", code, re.M) == expected,
            "Axiom prints differ from the reviewed list for " + stem)
    if stem in EXTRA:
        declared = re.findall(r"^theorem (\S+)", code, re.M)
        require(tuple(declared) == EXTRA[stem][1], "Unexpected declarations for " + stem)
    record = re.compile(r"'([^'\n]+)' depends on axioms:\s*(\[[^\]]*\])|"
                        r"'([^'\n]+)' does not depend on any axioms")
    rows = [(name or empty, parse_axioms(raw_set or "[]"))
            for name, raw_set, empty in record.findall(raw)]
    require([n for n, _ in rows] == expected and not record.sub("", raw).strip(),
            "Missing, repeated or malformed axiom output for " + stem)
    return rows


def hashes(evidence):
    files = {"lean/release/" + s: HERE / s for s in ("refinements.py",
             *("refinements/" + n + ".lean" for n in EXTRA))}
    for name in ("project/tools.sha256", "project/objects.sha256", "project/lean-version.txt",
                 "project/dependencies.json", "joint/stars.sha256", "joint/modules.txt",
                 "joint/inventory.tsv", "joint/InventoryRun.lean"):
        files["evidence/" + name] = evidence / name
    return {name: sha(path) for name, path in files.items()}


def review_source(evidence):
    # Keep the original import order so ownership of shared generated
    # declarations is stable in the extended inventory.
    core = (evidence / "joint/InventoryRun.lean").read_text(encoding="utf-8")
    marker = "\nset_option maxHeartbeats 0\n#audit_project\n#audit_paths\n"
    require(core.endswith(marker), "Unexpected core inventory driver")
    return core.removesuffix(marker) + "".join("import " + n + "\n" for n in MODULES) + marker


def modules(evidence):
    base = (evidence / "joint/modules.txt").read_text(encoding="utf-8").splitlines()
    result = sorted(set(base).union(MODULES))
    require(len(base) == 4236 and len(result) == 4244, "Incorrect supporting module list")
    return result


def original_log(evidence, stem):
    stage = "joint" if stem in audit.JOINT_GUARDS else "project"
    return (evidence / stage / (stem + ".log")).read_text(encoding="utf-8")


def generate(out, evidence, records):
    """Derive all tables again from the logs, including the extended inventory."""
    reviewed = names()
    module_list = modules(evidence)
    write_hashes(out / "inputs.sha256", hashes(evidence))
    (out / "Review.lean").write_text(review_source(evidence), encoding="utf-8")
    for key, lines in (("modules", module_list), ("roots", reviewed)):
        (out / (key + ".txt")).write_text("".join(n + "\n" for n in lines), encoding="utf-8")
    sources = {s + ".lean": source(s) for s in MODULES}
    sources["Review.lean"] = out / "Review.lean"
    table(out / "source-scan.tsv", ("layer", "file", "sha256", "bytes"),
          source_scan([("support", sources)]))
    raw = (records / "inventory.tsv").read_text(encoding="utf-8")
    counts = audit.validate_inventory(raw, module_list)
    core = (evidence / "joint/inventory.tsv").read_text(encoding="utf-8")
    require(set(core.splitlines()[:-1]) <= set(raw.splitlines()), "Different core declaration counts")
    trees, totals = routes.read_paths((records / "Paths.log").read_text(encoding="utf-8"),
                                     module_list, reviewed)
    for root, tree in trees.items():
        require(tree[root][2] == reviewed[root], "Theorem in an unexpected module " + root)
    table(out / "paths.tsv", ("module_of_root", "root", "depth", "name", "via", "module", "kind"),
          ((reviewed[k], k, d, name, v, mod, kind) for k, tree in trees.items()
           for name, (d, v, mod, kind) in tree.items()))
    table(out / "reachability.tsv", ("module_of_root", "root", "declarations", "modules", "retained"),
          ((reviewed[k], k, *v) for k, v in totals.items()))
    entries = []
    for stem in (*CHECKED, *EXTRA):
        log = ((records / (stem + ".log")).read_text(encoding="utf-8") if stem in EXTRA
               else original_log(evidence, stem))
        entries.extend((stem, n, ax) for n, ax in check_log(stem, log))
    table(out / "theorems.tsv", ("module", "declaration", "axioms"), entries)
    counts.update(named_theorems=len(entries), additional_named_theorems=sum(
        len(ns) for _, ns in EXTRA.values()), supporting_modules=len(MODULES))
    audit.write_json(out / "summary.json", counts)
    return counts


def validate(records, evidence):
    objects = read_hashes(records / "objects.sha256")
    audit.check_objects(objects, MODULES)
    require(all(re.fullmatch(r"(?:[a-zA-Z]+)\.(?:olean(?:\.server|\.private)?|ir)", f)
                and f.split(".")[0] in MODULES for f in objects), "Unrecognized supporting object")
    with tempfile.TemporaryDirectory() as space:
        scratch = Path(space).resolve()
        counts = generate(scratch, evidence, records)
        verify.compare_files(scratch, records)
    return counts


def confirm_project(evidence, stars):
    audit.lake_check()
    metadata = json.loads((evidence / "project/dependencies.json").read_text(encoding="utf-8"))
    require(audit.pins() == metadata, "Different dependency checkouts")
    version = (evidence / "project/lean-version.txt").read_text(encoding="utf-8").strip()
    require("4.36.0-rc1" in version and audit.command(["lean", "--version"]).strip() == version,
            "Different Lean version")
    require(audit.object_hashes(audit.OBJECTS) == read_hashes(evidence / "project/objects.sha256")
            and audit.object_hashes(stars) == read_hashes(evidence / "joint/stars.sha256"),
            "Fresh project objects do not match their audit receipts")
    require(not (stars / "PEPSProofs").exists() and not (stars / "Lean.olean").exists()
            and not (stars / "PEPSProofs.olean").exists(), "Unexpected shadow module")


def compile_support(out, evidence, folder, env):
    for stem in MODULES:
        print("Checking", stem, flush=True)
        shutil.copyfile(source(stem), folder / (stem + ".lean"))
        raw = audit.command([*audit.LEAN_CMD, "-o", stem + ".olean", stem + ".lean"], folder, env)
        if stem in EXTRA:
            check_log(stem, raw)
            (out / (stem + ".log")).write_text(raw, encoding="utf-8")
        else:
            audit.check_guard(stem, raw)
            require(raw == original_log(evidence, stem), "Different core check for " + stem)
    objects = audit.object_hashes(folder)
    audit.check_objects(objects, MODULES)
    write_hashes(out / "objects.sha256", objects)
    return objects


def inspect_support(out, evidence, folder, env):
    with tempfile.TemporaryDirectory() as tmp:
        for stem in ("Inventory", "Paths"):
            audit.command([*audit.LEAN_CMD, "-o", str(Path(tmp, stem + ".olean")), stem + ".lean"],
                          TOOLS, env)
        for key, values in (("modules", modules(evidence)), ("roots", names())):
            Path(tmp, key).write_text("".join(n + "\n" for n in values), encoding="utf-8")
        env = dict(env, PEPS_AUDIT_MODULES=str(Path(tmp, "modules")),
                   PEPS_AUDIT_ROOTS=str(Path(tmp, "roots")),
                   LEAN_PATH=tmp + os.pathsep + env["LEAN_PATH"])
        print("Auditing the extended declaration list and tracing supporting results", flush=True)
        raw = audit.command([*audit.LEAN_CMD, "--stdin"], folder, env, review_source(evidence))
    body, start, rest = raw.partition("PEPS_LINK\t")
    require(start and body.endswith("\n"), "Missing supporting proof paths")
    (out / "inventory.tsv").write_text(body, encoding="utf-8")
    (out / "Paths.log").write_text(start + rest, encoding="utf-8")
    generate(out, evidence, out)


def worker(fresh, evidence, stars, out):
    """The modules imported by this process must be the checked fresh copy."""
    require(LEAN == fresh / "lean", "Unexpected project in the worker")
    start = datetime.now(timezone.utc)
    snapshot = hashes(evidence)
    verify.verify_evidence(evidence, LEAN, stars)
    confirm_project(evidence, stars)
    paths = audit.lake_paths()
    for path in [stars, *map(Path, paths.split(os.pathsep))]:
        require(not any((path / (stem + ".olean")).exists() for stem in MODULES),
                "Unexpected supporting module on search path")
    out.mkdir()
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp).resolve()
        shutil.copyfile(LEAN / "lean-toolchain", folder / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), str(stars), paths)))
        objects = compile_support(out, evidence, folder, env)
        inspect_support(out, evidence, folder, env)
        require(objects == audit.object_hashes(folder), "Supporting objects changed")
    confirm_project(evidence, stars)
    require(snapshot == hashes(evidence), "Supporting inputs changed")
    require(verify.regular_files(out) == FILES, "Unexpected supporting records")
    result = validate(out, evidence)
    end = datetime.now(timezone.utc)
    audit.write_json(out / "run.json", {"start": start.isoformat(), "finish": end.isoformat(),
                     "inputs_sha256": sha(out / "inputs.sha256"),
                     "objects_sha256": sha(out / "objects.sha256"),
                     "summary_sha256": sha(out / "summary.json")})
    print("Supporting checks complete", result, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh", type=Path, help="directory created by replay.py")
    parser.add_argument("--stars", type=Path, help="override the work directory of the star build")
    parser.add_argument("--evidence", type=Path, help="override the core evidence directory")
    parser.add_argument("--output", type=Path, help="new output directory for supporting proof records")
    args = parser.parse_args()
    fresh = args.fresh.resolve()
    project = fresh / "lean"
    stars = (args.stars or project / ".lake/v1-stars").resolve()
    evidence = (args.evidence or fresh / "evidence").resolve()
    dest = args.output or evidence / "refinements"
    if dest.exists() or dest.is_symlink():
        parser.error("choose a new directory for the supporting proof records")
    require(inputs(fresh) == inputs(), "Original and fresh inputs differ")
    tools = audit.tool_hashes()
    require(tools == read_hashes(evidence / "project/tools.sha256") and all(
        (project / k).resolve() == project / k and sha(project / k) == h for k, h in tools.items()),
        "Different audit tools in the fresh replay")
    # The child imports audit.py from the fresh build. Its Lean paths,
    # module lists and dependency checks therefore refer to that build.
    code = ("import runpy, sys; from pathlib import Path; "
            "runpy.run_path(sys.argv[1])['worker'](*map(Path, sys.argv[2:]))")
    subprocess.run([sys.executable, "-B", "-u", "-c", code, Path(__file__).resolve(),
                    fresh, evidence, stars, dest.resolve()], cwd=project / "release",
                   env=replay.replay_env(2), check=True)


if __name__ == "__main__":
    main()
