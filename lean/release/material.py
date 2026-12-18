"""Verify the generated numerical inputs and the exact module closure."""

from __future__ import annotations

import hashlib
from pathlib import Path

from common import IMPORT, LEAN, ROOT, SPIN_DIRS, TOOLS, require, sha, star, source_scan, table

# SHA-256 of sorted "digest  filename\n" records. The two star runs
# independently match both the integer rows and all copied/generated Lean.
DIGESTS = {
    "spin": "f8d3f6d9676ba1b22e5a14e1ab6908bda63596c80cf384d1b4d5928edaba50a8",
    "stars": "8b35954c88bc9c69df5235367a42e39cb246c2d5a13392ff7f1185c4f98e23ce",
    "rows": "b9de0e00e933fe86f327771cc1f1bd3e1ae36c28877433c7fd5bc5895fa9290d",
}


def check_digest(key, paths):
    h = hashlib.sha256()
    for name, f in sorted(paths.items()):
        require(f.resolve() == f and f.is_file(), f"Invalid generated file {name}")
        h.update(f"{sha(f)}  {name}\n".encode())
    require(h.hexdigest() == DIGESTS[key], f"Unexpected {key} hash")
    return h.hexdigest()


def spin_sources(lean=LEAN):
    spin = {f.relative_to(lean).as_posix(): f for folder in SPIN_DIRS
            for f in (lean / "PEPSProofs" / folder).rglob("*.lean")}
    require(len(spin) == 467, "Incomplete or extraneous spin modules")
    check_digest("spin", spin)
    return spin


def star_sources(work):
    files = {f.name: f for f in work.glob("*.lean")}
    integers = {f.name: f for f in work.glob("*.rows")}
    require(len(files) == 1695 and len(integers) == 8, "Incomplete or extraneous star files")
    check_digest("stars", files)
    check_digest("rows", integers)
    hand = sorted(star.HERE.glob("*.lean"))
    require(len(hand) == 21 and all(files[f.name].read_bytes() == f.read_bytes() for f in hand),
            "Different handwritten certificate modules")
    order = star.build_order(work)
    require(order[-9:] == [*star.SAMPLING, "ThroughEight", "ThroughSeven"] and
            star.project_targets(order) == star.THROUGH_SEVEN_TARGETS,
            "Incomplete final chain")
    return files


def star_table(work):
    result = []
    for name, case in star.STARS.items():
        files = sorted(work.glob(case.prefix + "Witness*.lean"))
        h = hashlib.sha256()
        for f in files:
            h.update(f.read_bytes())
        require((len(files), h.hexdigest()) == star.DIGESTS[name], f"Wrong witness for {name}")
        data = work / (name + ".rows")
        with data.open("rb") as f:
            n = sum(1 for _ in f)
        result.append((name, n, sha(data), len(files), h.hexdigest()))
    require(sum(r[1] for r in result) == 211281 and sum(r[3] for r in result) == 1674,
            "Invalid numerical table sizes")
    return result


def modules(data, spin, stars):
    project = {name.removeprefix("lean/"): ROOT / name for name in data
               if name.startswith("lean/PEPSProofs/") and name.endswith(".lean")}
    for file in ("PEPSProofs.lean", "Audit.lean"):
        project[file] = LEAN / file
    project.update(spin)
    proj = {name.removesuffix(".lean").replace("/", "."): f for name, f in project.items()}
    cert = {Path(name).stem: f for name, f in stars.items()}
    require(len(proj) == 2541 and not proj.keys() & cert.keys(), "Unexpected project module set")
    return proj, cert


def dependencies(files):
    refs = {}
    for mod, f in files.items():
        names = set(IMPORT.findall(f.read_text(encoding="utf-8")))
        missing = {n for n in names if n.startswith("PEPSProofs.") and n not in files}
        require(not missing, f"Untracked imports for {mod} {missing}")
        refs[mod] = sorted(names & files.keys())
    return refs


def inventory_source(refs):
    # Import all roots, including proof files outside the public entry module.
    deps = {name for group in refs.values() for name in group}
    roots = sorted(set(refs) - deps)
    require("ThroughSeven" in roots and "Audit" in roots, "Missing inventory roots")
    return ("import Inventory\nimport Paths\n" + "".join("import " + n + "\n" for n in roots)
            + "\nset_option maxHeartbeats 0\n#audit_project\n#audit_paths\n")


def scan(out, data, spin, stars, reports):
    project = {n: ROOT / n for n in data if n.endswith(".lean")}
    guards = {f.name: f for f in TOOLS.glob("*.lean")}
    require(len(project) == 2454 and set(guards) == {
                "Inventory.lean", "Contracts.lean", "ClosingStats.lean", "Grouping.lean",
                "SuccessEvents.lean", "CostBounds.lean", "Paths.lean",
                "Measurement.lean", "JointSampling.lean"},
            "Unexpected source or audit tool set")
    require(set(reports) == {"InventoryRun.lean", "Report.lean", "Parameter105.lean"},
            "Missing audit sources")
    groups = (("project", project), ("spin", spin), ("stars", stars),
              ("guards", guards), ("reports", reports))
    table(out / "source-scan.tsv", ("layer", "file", "sha256", "bytes"), source_scan(groups))
