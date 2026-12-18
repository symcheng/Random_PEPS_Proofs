"""Linux worker for a prepared flagship replay. Requires Python 3.9+ and Lean."""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
LEAN = ["lean", "-j", "2", "-s", "65536", "-DwarningAsError=true", "-DrelaxedAutoImplicit=false"]
VERSION = "4.36.0-rc1"
COMMIT = "c9afcddf514a6772bd4d649f7cfc04eff0b9f15e"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def checked(root, manifest):
    names = set()
    for row in (HERE / manifest).read_text().splitlines():
        value, relative = row.split("  ", 1)
        name = Path(relative)
        check(name.as_posix() == relative and not name.is_absolute() and ".." not in name.parts
              and relative not in names, "Invalid manifest entry: " + relative)
        check(digest(root / name) == value, "SHA-256 mismatch: " + relative)
        names.add(relative)
    check(names, "Empty manifest: " + manifest)
    return names


def run(args):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    check("version " + VERSION + "," in version and COMMIT in version, "Wrong Lean: " + version)
    print(version, flush=True)
    check(args.jobs > 0, "Invalid parallelism")
    plan = json.loads((HERE / "plan.json").read_text())
    out = args.output.resolve()
    out.mkdir()
    obj = out / "obj"
    obj.mkdir()
    logs = out / "logs"
    logs.mkdir()

    def verify():
        checked(HERE, "sources.sha256")
        project = checked(args.project, "project.sha256") | checked(args.project, "ir.sha256")
        stars = checked(args.stars, "stars.sha256")
        check(not (project & stars), "Overlapping base artifacts")
        return [(args.project, project), (args.stars, stars)]

    # Use an empty package tree. In particular a cached LowCorner object is
    # never on the search path, even if it exists in the original workspace.
    for source, files in verify():
        for name in files:
            target = obj / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to((source / name).resolve(strict=True))
    packages = sorted(args.packages.resolve().glob("*/.lake/build/lib/lean"))
    check(packages and all(not (p / "PEPSProofs").exists() for p in packages),
          "Expected the pinned Lake dependency build directories")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *packages])),
               PEPS_AUDIT_MODULES=str(HERE / "modules.txt"), PEPS_AUDIT_ROOTS=str(HERE / "roots.txt"))

    def build(name):
        rel = name.replace(".", "/")
        flags = [] if name in ("AuditAll", "Parameter105") else ["-o", str(obj / (rel + ".olean"))]
        print("START", name, flush=True)
        log = logs / (name + ".log")
        with log.open("w") as stream:
            proc = subprocess.run([*LEAN, "-R", ".", *flags, rel + ".lean"], cwd=HERE, env=env,
                                  stdout=stream, stderr=subprocess.STDOUT)
        if proc.returncode:
            print(log.read_text()[-2000:], flush=True)
            raise RuntimeError(f"{name} failed with status {proc.returncode}")
        print("PASS", name, flush=True)

    done = set()
    active = {}
    pending = dict(plan)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while active or pending:
            for name in tuple(pending):
                if len(active) < args.jobs and done.issuperset(pending[name]):
                    active[pool.submit(build, name)] = name
                    del pending[name]
            check(active, "Cycle or unsatisfied dependency: " + repr(pending))
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(active.pop(future))

    # Check every source and reused object again after the last Lean process.
    verify()
    table = "".join(f"{digest(obj / n)}  {n}\n" for n in sorted(
        stem.replace(".", "/") + ".olean" for stem in plan if stem not in ("AuditAll", "Parameter105")))
    (logs / "compiled.sha256").write_text(table)
    (logs / "build.json").write_text(json.dumps({
        "lean": version, "sources_sha256": digest(HERE / "sources.sha256"),
        "compiled_sha256": digest(logs / "compiled.sha256"), "commands": len(done)
    }, indent=2) + "\n")
    print("Lean checks complete. Validate the logs with replay.py.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("project", "stars", "packages", "output"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--jobs", default=4, type=int)
    run(parser.parse_args())
