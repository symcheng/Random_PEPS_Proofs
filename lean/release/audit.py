"""Run the project checks or the joined main-text audit on newly compiled objects."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

from common import (LEAN, ROOT, TOOLS, inputs, parse_axioms, project_targets, require, sha, table,
                    write_hashes)
import checker_audits
import material
import paper
import routes


LEAN_CMD = ["lean", "-j", "2", "-s", "65536", "-DwarningAsError=true", "-DrelaxedAutoImplicit=false"]
OBJECTS = LEAN / ".lake/build/lib/lean"
EXTRA_CHECKS = ("check_six_dimer_table", "check_seven_bond_costs", "check_seven_bond_kernel",
                "check_seven_bond_windows", "check_seven_polygon_turn", "check_eight_window_table")


# Additional claims are checked as standalone Lean sources over the same
# fresh project objects. Keep an explicit list so that losing a printed
# theorem cannot silently reduce coverage.
SUPPLEMENTS = {
    "CostBounds": (
        "Release.PolynomialCost.scale_ge",
        "Release.PolynomialCost.add",
        "Release.PolynomialCost.mul",
        "Release.PolynomialCost.const",
        "Release.PolynomialCost.size",
        "Release.PolynomialCost.power",
        "Release.PolynomialCost.split_budget",
        "Release.PolynomialCost.cap",
        "Release.PolynomialCost.norm",
        "Release.PolynomialCost.projector",
        "Release.PolynomialCost.observable",
        "Release.PolynomialCost.uniform_outputs",
        "Release.PolynomialCost.five_norm",
        "Release.PolynomialCost.five_observable",
        "Release.PolynomialCost.scaled",
        "Release.PolynomialCost.five_outputs",
        "Release.PolynomialCost.frontier_norm",
    ),
    "Measurement": (
        "ReadoutBorn.sparse_with_circuit",
        "ReadoutBorn.dense_pair_with_circuit",
        "ReadoutBorn.dense_sampler_with_circuit",
    ),
    "Grouping": (
        "GaugeGrouping.growing_sign_exponent",
        "GaugeGrouping.growing_sampling_event",
        "GaugeGrouping.ideal_sampling_on_event",
    ),
    "SuccessEvents": (
        "Circuit.Builds.measurable_comp",
        "Circuit.RealEval.measurable_comp",
        "BiasConstant.measurable_success",
        "BiasConstant.fixed_bias_certified",
    ),
}
JOINT_GUARDS = {"JointSampling": ("ReadoutBorn.checkerboard_with_circuits",)}
GUARDS = ("Contracts", "ClosingStats", *SUPPLEMENTS)
CONTRACTS = 47
CLOSING = "ProfileDAG 32 roots, 217764 cells, 111559 shared values, 4935 transitions, 2108597 edges"


def check_guard(stem, raw):
    if stem == "ClosingStats":
        require(raw.strip() == CLOSING, "Unexpected closing profile")
    elif stem == "Contracts":
        require(not raw.strip(), f"Unexpected diagnostics from {stem}\n{raw[:700]}")
    else:
        expected = ["PEPSProofs." + n for n in {**SUPPLEMENTS, **JOINT_GUARDS}[stem]]
        source = (TOOLS / (stem + ".lean")).read_text(encoding="utf-8")
        require(re.findall(r"^#print axioms (\S+)$", source, re.M) == expected,
                f"Wrong printed declarations in {stem}")
        found = []
        # Long names may cause Lean to wrap the list.
        pattern = r"'([^'\n]+)' depends on axioms:\s*(\[[^\]]*\])|'([^'\n]+)' does not depend on any axioms"
        for match in re.finditer(pattern, raw):
            name, axioms, empty = match.groups()
            parse_axioms(axioms or "[]")
            found.append(name or empty)
        require(found == expected and not re.sub(pattern, "", raw).strip(),
                f"Unexpected axiom audit in {stem}: {raw[:700]}")


def tool_hashes():
    tools = {"audit.py", "common.py", "checker_audits.py", "routes.py", "material.py", "paper.py",
             "replay.py", "verify_release.py", "test_release.py", "test_checker_audits.py", "inputs.sha256"}
    tools.update(p.name for p in TOOLS.glob("*.lean"))
    return {"release/" + name: sha(TOOLS / name) for name in sorted(tools)}


def command(args, cwd=LEAN, env=None, source=None):
    result = subprocess.run(args, cwd=cwd, env=env, input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Failed {args[0]} ({result.returncode})\n{result.stdout[-2500:]}")
    return result.stdout


def pins():
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    locked = {}
    for package in manifest["packages"]:
        name = package["name"]
        path = LEAN / manifest["packagesDir"] / name
        require(path.is_dir() and not path.is_symlink(), f"Missing dependency {name}")
        rev = command(["git", "rev-parse", "HEAD"], path).strip()
        require(rev == package["rev"] and not command(["git", "status", "--porcelain",
                "--untracked-files=no"], path).strip(), f"Modified dependency {name}")
        locked[name] = rev
    require(len(locked) == 14, "Incomplete dependency lock")
    return locked


def lake_paths():
    # Convert every relative search path BEFORE entering a temporary directory.
    raw = command(["lake", "env", sys.executable, "-B", "-c",
                   "import os; print('LEAN_PATH=' + os.environ['LEAN_PATH'])"])
    paths = [str(Path(LEAN, p).resolve()) for p in raw.split("LEAN_PATH=")[-1].strip().split(os.pathsep) if p]
    matches = [Path(p) for p in paths if (Path(p) / "PEPSProofs").is_dir()
               or (Path(p) / "PEPSProofs.olean").is_file()]
    require(matches == [OBJECTS], "Wrong or ambiguous project search path")
    require(not any((Path(p) / "ThroughSeven.olean").exists() for p in paths),
            "A star certificate is already on the project search path")
    return os.pathsep.join(paths)


def lake_check():
    return command(["lake", "--no-build", "build", *project_targets()])


def object_hashes(folder):
    # Lean 4 may load split olean sections and interpreter code.
    result = {}
    for f in sorted(folder.rglob("*")):
        if not f.name.endswith((".olean", ".olean.server", ".olean.private", ".ir")):
            continue
        require(f.resolve() == f and f.is_file() and f.stat().st_size, f"Invalid object {f.name}")
        result[f.relative_to(folder).as_posix()] = sha(f)
    return result


def fresh_traces(modules, objects):
    """A local compile command for each source in the fresh build, with no machine paths published."""
    for name, path in sorted(modules.items()):
        obj = name.replace(".", "/") + ".olean"
        target = OBJECTS / obj
        trace = json.loads(target.with_suffix(".trace").read_text(encoding="utf-8"))
        require(trace.get("synthetic") is False, f"Missing real trace for {name}")
        logs = [entry["message"] for entry in trace["log"]]
        command_line = f"{path} -o {target} -i "
        require(any(command_line in line and " --setup " in line and "--json" in line for line in logs),
                f"No compiler invocation for current source and output of {name}")
        yield name, sha(path), objects[obj]


def check_objects(project, modules):
    actual = {s for s in project if s.endswith(".olean")}
    expected = {n.replace(".", "/") + ".olean" for n in modules}
    require(expected == actual, f"Different module set {sorted(actual ^ expected)[:12]}")


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def test_programs(out):
    out.mkdir()
    for script in EXTRA_CHECKS:
        print("Checking", script, flush=True)
        text = command([sys.executable, "-B", script + ".py"])
        require(text.strip(), f"Missing diagnostic from {script}")
        (out / (script + ".log")).write_text(text, encoding="utf-8")
    tests = ["test_seven_polygon_turn", "test_checkerboard_coverage", "test_seven_spin_blocks"]
    for cwd, modules, key in [(LEAN, tests, "project"), (TOOLS, ["test_checker_audits", "test_release"], "release")]:
        print("Running", key, "unit tests", flush=True)
        log = command([sys.executable, "-B", "-m", "unittest", *modules], cwd)
        require(log.strip().endswith("OK"), "Unconfirmed unit test run")
        (out / (key + ".log")).write_text(log, encoding="utf-8")


def audit_project(out, jobs):
    """Independent of the star work directory. No certificate is on LEAN_PATH."""
    out.mkdir()
    tools = tool_hashes()
    write_hashes(out / "tools.sha256", tools)
    data = inputs()
    spin = material.spin_sources()
    modules, _ = material.modules(data, spin, {})
    lock = pins()
    lake_check()
    base = lake_paths()
    project = object_hashes(OBJECTS)
    check_objects(project, modules)
    write_hashes(out / "objects.sha256", project)
    table(out / "compilations.tsv", ("module", "source_sha256", "olean_sha256"), fresh_traces(modules, project))
    write_json(out / "dependencies.json", lock)
    version = command(["lean", "--version"]).strip()
    require("4.36.0-rc1" in version, "Unexpected Lean version")
    (out / "lean-version.txt").write_text(version + "\n", encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=base)
    check = command([*LEAN_CMD, "Audit.lean"], LEAN, env)
    (out / "Audit.log").write_text(check, encoding="utf-8")
    summary = re.findall(r"Checked axioms for (\d+) PEPSProofs theorem declarations", check)
    require(summary and int(summary[-1]) > 0, "Missing Audit.lean receipt in Lean output")
    test_programs(out / "tests")
    for stem in GUARDS:
        print("Checking", stem, flush=True)
        raw = command([*LEAN_CMD, stem + ".lean"], TOOLS, env)
        check_guard(stem, raw)
        (out / f"{stem}.log").write_text(raw, encoding="utf-8")
    examples = len(re.findall("^example\\b", (TOOLS / "Contracts.lean").read_text(encoding="utf-8"), re.M))
    require(examples == CONTRACTS, "Missing independent statement checks")
    # Each checker runs in its own empty folder with absolute, checked paths.
    command_line = [sys.executable, "-B", "release/checker_audits.py",
                    "--out", str(out / "checkerboard"), "--jobs", str(jobs)]
    subprocess.run(command_line, cwd=LEAN, env=env, check=True)
    checker_audits.verify(out / "checkerboard")
    lake_check()
    require(tool_hashes() == tools and inputs() == data and pins() == lock and material.spin_sources() == spin and
            object_hashes(OBJECTS) == project, "Changed inputs in the project audit")
    write_json(out / "project.json", {"modules": len(modules), "contracts": examples, "audits": 358,
                                     "additional_theorems": sum(map(len, SUPPLEMENTS.values())),
                                     "default_import_theorems": int(summary[-1])})
    print("Project audit passed", flush=True)


def validate_inventory(text, names):
    found = {}
    totals = []
    for line in text.splitlines():
        tag, key, *raw = line.split("\t")
        require(tag in ("PEPS_MODULE", "PEPS_TOTAL") and len(raw) == 3,
                f"Unrecognized inventory output {line[:120]}")
        counts = tuple(map(int, raw))
        require(counts[0] >= counts[1] >= counts[2] >= 0, f"Invalid declaration count for {key}")
        if tag == "PEPS_TOTAL":
            totals.append((int(key), *counts))
        else:
            require(key not in found, f"Duplicate module {key}")
            found[key] = counts
    require(set(found) == set(names), "Incomplete declaration inventory")
    summary = {"modules": len(names), "declarations": 0, "theorems": 0, "private_theorems": 0}
    for field, n in zip(("declarations", "theorems", "private_theorems"), zip(*found.values())):
        summary[field] = sum(n)
    require(totals == [tuple(summary.values())] and summary["theorems"] > 0,
            "Invalid module or theorem totals")
    return summary


def inventory(out, refs, env):
    source = material.inventory_source(refs)
    (out / "InventoryRun.lean").write_text(source, encoding="utf-8")
    modules = out / "modules.txt"
    modules.write_text("".join(n + "\n" for n in sorted(refs)), encoding="utf-8")
    roots = out / "roots.txt"
    roots.write_text(routes.root_names(), encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        for stem in ("Inventory", "Paths"):
            command([*LEAN_CMD, "-o", str(Path(tmp, stem + ".olean")), stem + ".lean"], TOOLS, env)
        env = dict(env, PEPS_AUDIT_MODULES=str(modules), PEPS_AUDIT_ROOTS=str(roots),
                   LEAN_PATH=tmp + os.pathsep + env["LEAN_PATH"])
        log = command([*LEAN_CMD, "--stdin"], LEAN, env, source)
    record, start, rest = log.partition("PEPS_LINK\t")
    require(start and record.endswith("\n"), "No dependency paths in Lean output")
    (out / "inventory.tsv").write_text(record, encoding="utf-8")
    (out / "Paths.log").write_text(start + rest, encoding="utf-8")
    summary = validate_inventory(record, refs)
    routes.write_paths(out, start + rest, refs, out / "paper/direct-uses.tsv")
    return summary


def audit_joint(out, work):
    """Check previously compiled objects. Only a full replay attests to their compilation."""
    out.mkdir()
    tools = tool_hashes()
    write_hashes(out / "tools.sha256", tools)
    data = inputs()
    dep_lock = pins()
    spin = material.spin_sources()
    stars = material.star_sources(work)
    proj, cert = material.modules(data, spin, stars)
    lake_check()
    project = object_hashes(OBJECTS)
    checked = object_hashes(work)
    check_objects(project, proj)
    check_objects(checked, cert)
    require(not (work / "PEPSProofs").exists() and not (work / "Lean.olean").exists(),
            "Unexpected shadow module")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(work), lake_paths())))
    require(not (work / "PEPSProofs.olean").exists(), "Shadowed project")
    write_hashes(out / "project.sha256", project)
    write_hashes(out / "stars.sha256", checked)
    # Canonical dependency order, independent of worker completion times.
    table(out / "star-build.tsv", ("ordinal", "module", "source_sha256", "olean_sha256"),
          ((i, name, sha(cert[name]), checked[name + ".olean"])
           for i, name in enumerate(material.star.build_order(work), 1)))
    table(out / "tables.tsv", ("star", "rows", "rows_sha256", "modules", "lean_sha256"),
          material.star_table(work))
    paper.audit(out / "paper", env, LEAN_CMD)
    for stem in JOINT_GUARDS:
        print("Checking", stem, flush=True)
        raw = command([*LEAN_CMD, stem + ".lean"], TOOLS, env)
        check_guard(stem, raw)
        (out / f"{stem}.log").write_text(raw, encoding="utf-8")
    refs = material.dependencies({**proj, **cert})
    table(out / "imports.tsv", ("module", "imports"), ((k, dep) for k in sorted(refs) for dep in refs[k]))
    print("Auditing all project and generated declarations", flush=True)
    counts = inventory(out, refs, env)
    reports = {f.name: f for f in out.rglob("*.lean")}
    material.scan(out, data, spin, stars, reports)
    lake_check()
    require(tool_hashes() == tools and inputs() == data and pins() == dep_lock and material.spin_sources() == spin and
            material.star_sources(work) == stars and object_hashes(OBJECTS) == project and
            object_hashes(work) == checked, "Inputs changed during the joint audit")
    write_json(out / "inventory.json", counts)
    print("Verified 14/14 main labels and 105 instances.", counts, flush=True)


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("project", "joint"))
    parser.add_argument("--out", required=True, type=Path, help="new evidence directory")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--stars", type=Path, help="freshly built star sources and objects for joint")
    args = parser.parse_args()
    if args.stage == "joint" and not args.stars:
        parser.error("--stars is required for the joint audit")
    if args.jobs < 1:
        parser.error("a positive worker count is required")
    if args.stage == "project":
        audit_project(args.out.resolve(), args.jobs)
    else:
        audit_joint(args.out.resolve(), args.stars.resolve())


if __name__ == "__main__":
    cli()
