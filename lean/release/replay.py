"""Rebuild v1.0 in a new directory using only source inputs and pinned external packages."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

import audit
from common import LEAN, ROOT, TOOLS, inputs, project_targets, require, star
import material


def prepare(destination, packages):
    """Do not import a project build, generated source, or prior audit log."""
    original = inputs()
    destination.mkdir(parents=True)
    project = destination / "lean"
    for name in original:
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, path)
    tools = project / "release"
    tools.mkdir()
    for f in TOOLS.iterdir():
        if f.suffix in (".py", ".lean") or f.name == "inputs.sha256":
            require(f.is_file() and not f.is_symlink(), f"Invalid tool {f.name}")
            shutil.copyfile(f, tools / f.name)
    require(not (project / ".lake").exists() and not any(destination.rglob("*.olean*")),
            "Project cache present before build")
    if packages is not None:
        require(packages.is_dir() and not any(packages.rglob("PEPSProofs.olean")) and
                not any(packages.rglob("PEPSProofs")), "Expected external packages only")
        shutil.copytree(packages, project / ".lake/packages", symlinks=True)
    require(inputs(destination) == original, "Snapshot changed during setup")
    return project


def build(jobs, fetch_cache):
    """This runs in the new copy. Start with an empty project output tree."""
    original = inputs()
    require(not (LEAN / ".lake/build").exists(), "Use a fresh destination.")
    if fetch_cache:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=LEAN, check=True)
    # Lake fetches missing dependencies at their manifest revisions.
    subprocess.run(["lake", "env", "lean", "--version"], cwd=LEAN, check=True)
    require(inputs() == original, "Lake changed the pinned inputs")
    audit.pins()
    require(not (LEAN / ".lake/build/lib/lean/PEPSProofs").exists(), "Unexpected local build")
    print("Generating spin blocks", flush=True)
    subprocess.run([sys.executable, "-B", "emit_seven_spin_blocks.py"], cwd=LEAN, check=True)
    material.spin_sources()
    print("Building the full project", flush=True)
    subprocess.run(["lake", "build", *project_targets()], cwd=LEAN, check=True)
    evidence = ROOT / "evidence"
    evidence.mkdir()
    audit.audit_project(evidence / "project", jobs)

    work = LEAN / ".lake/v1-stars"
    work.mkdir()
    print("Recomputing the eight star tables", flush=True)
    star.generate(work, with_sampling=True, case="all", through_seven=True)
    material.star_sources(work)
    require(not any(work.glob("*.olean*")), "Unexpected certificate objects")
    before = audit.object_hashes(audit.OBJECTS)
    os.environ["LEAN_PATH"] = audit.lake_paths()
    try:
        star.verify(work, no_lean_memory_limit=True, audit_coverage=True, jobs=jobs)
    finally:
        del os.environ["LEAN_PATH"]
    require(audit.object_hashes(audit.OBJECTS) == before, "A project object changed")
    audit.audit_joint(evidence / "joint", work)
    require(inputs() == original, "Source drift")
    import verify_release
    summary = verify_release.verify_evidence(evidence, LEAN, work)
    print("Checked fresh evidence", summary, flush=True)
    print("Clean replay complete. Evidence written to", evidence, flush=True)


def replay_env(threads):
    """Keep toolchain selection and the project cache independent of the calling shell."""
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads), PYTHONNOUSERSITE="1",
               LAKE_ARTIFACT_CACHE="false", LAKE_CACHE_DIR="", LAKE_NO_CACHE="true")
    # --no-cache also suppresses the explicit mathlib cache download in build().
    # A caller may still supply a trusted cache of external dependencies.
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "PYTHONPATH", "ELAN_TOOLCHAIN",
                "LAKE_OVERRIDE_LEAN", "LAKE_HOME", "LEAN_GITHASH"):
        env.pop(var, None)
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new, non-existing work directory")
    parser.add_argument("--packages", type=Path, help="copy a trusted .lake/packages at the locked revisions")
    parser.add_argument("--jobs", type=int, default=1, help="parallel certificate checks")
    parser.add_argument("--threads", type=int, default=4, help="Lake build threads")
    parser.add_argument("--no-cache", action="store_true", help="do not fetch the mathlib binary cache")
    args = parser.parse_args()
    if args.jobs < 1 or args.threads < 1:
        parser.error("worker and thread counts must be positive")
    dest = args.destination.resolve()
    if dest.exists() or args.destination.is_symlink():
        parser.error("use a new directory for the replay")
    project = prepare(dest, args.packages.resolve() if args.packages else None)
    env = replay_env(args.threads)
    code = "import replay; replay.build(" + str(args.jobs) + ", " + str(
        not (args.no_cache or args.packages)) + ")"
    subprocess.run([sys.executable, "-B", "-u", "-c", code], cwd=project / "release", env=env, check=True)


if __name__ == "__main__":
    main()
