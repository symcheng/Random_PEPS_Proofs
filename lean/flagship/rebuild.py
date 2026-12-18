"""Rebuild and compare the complete v1.1 Lean audit in a new Linux directory."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "release"))
import common as c
import replay as core
from common import require, sha
from flagship import replay, worker

EVIDENCE = c.ROOT / "evidence"
PYTHON = [sys.executable, "-B", "-u"]


def dependencies(project):
    """Check the external packages in the selected core, even when reusing one."""
    lock = c.LEAN / "lake-manifest.json"
    require(sha(lock) == sha(project / "lake-manifest.json"), "Different Lake manifest")
    manifest = json.loads(lock.read_text(encoding="utf-8"))
    packages = project / manifest["packagesDir"]
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(len(pins) == 14 and pins == json.loads((EVIDENCE / "project/dependencies.json").read_text(encoding="utf-8")),
            "Different dependency revisions")
    for name, rev in pins.items():
        path = packages / name
        require(path.is_dir() and not path.is_symlink(), "Missing external checkout " + name)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        changes = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                          cwd=path, text=True)
        require(head == rev and not changes, "Modified external package " + name)
    paths = sorted(packages.glob("*/.lake/build/lib/lean"))
    require(paths and all(p.relative_to(packages).parts[0] in pins and
                          not (p / "PEPSProofs").exists() for p in paths),
            "Unexpected dependency build directory")
    return packages, paths


def build_core(work, args, env):
    if args.reuse_core:
        chosen = args.reuse_core.resolve()
        require((chosen / "lean/.lake").is_dir(), "Expected a completed core containing lean/.lake")
        print("Reusing a core subject to the archived object hashes.", flush=True)
        return chosen
    fresh = work / "core"
    flags = ["--jobs", str(args.jobs), "--threads", str(args.threads)]
    if args.no_cache:
        flags.append("--no-cache")
    if args.packages:
        flags.extend(["--packages", str(args.packages.resolve())])
    for script, opts in (("replay.py", flags), ("refinements.py", [])):
        subprocess.run([*PYTHON, str(c.TOOLS / script), str(fresh), *opts],
                       cwd=c.ROOT, env=env, check=True)
    return fresh


def reports(job, results, paths, env):
    """Reproduce the two follow-up reports outside the original 71-command batch."""
    obj = results / "obj"
    extra = results / "reports"
    extra.mkdir()
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [obj, *paths])),
               PEPS_AUDIT_MODULES=str(job / "modules.txt"), PEPS_AUDIT_ROOTS=str(job / "roots.txt"))
    for name in ("Report", "CountComparisons"):
        lean = name + ".lean"
        shutil.copyfile(HERE / lean, extra / lean)
        log = extra / (name + ".log")
        with log.open("wb") as stream:
            run = subprocess.run([*worker.LEAN, "-R", ".", lean], cwd=extra, env=env,
                                 stdout=stream, stderr=subprocess.STDOUT)
        require(run.returncode == 0 and sha(log) == sha(EVIDENCE / log.name),
                f"Report failed or differs from the archive. Inspect {log}")
    # The core files here are deliberately symlinks to the prechecked objects.
    for manifest in (job / "project.sha256", job / "stars.sha256", job / "ir.sha256",
                     results / "logs/compiled.sha256"):
        for name, digest in c.read_hashes(manifest).items():
            require(sha(obj / name) == digest, "Object changed during report generation: " + name)


def run(args):
    work = args.destination.resolve()
    require(not work.exists() and not args.destination.is_symlink() and c.ROOT not in work.parents,
            "Use a new destination outside the source directory")
    require(sys.version_info >= (3, 9) and __debug__, "Use Python 3.9+ without -O")
    require(sys.platform == "linux" and platform.machine() == "x86_64", "Use x86-64 Linux")
    env = dict(core.replay_env(args.threads), PYTHONUTF8="1")
    work.mkdir(parents=True)
    job = work / "input"
    replay.prepare(EVIDENCE, job)
    replay.check(EVIDENCE, job, EVIDENCE)
    project = build_core(work, args, env) / "lean"
    packages, paths = dependencies(project)
    out = work / "output"
    env["ELAN_TOOLCHAIN"] = (c.LEAN / "lean-toolchain").read_text(encoding="utf-8").strip()
    subprocess.run([*PYTHON, str(job / "worker.py"), "--project", str(project / ".lake/build/lib/lean"),
                    "--stars", str(project / ".lake/v1-stars"), "--packages", str(packages),
                    "--jobs", str(args.jobs), "--output", str(out)], cwd=job, env=env, check=True)
    record = work / "audit"
    replay.collect(EVIDENCE, job, out / "logs", record)
    summary = replay.check(EVIDENCE, job, record)
    for path in record.iterdir():
        require(sha(path) == sha(EVIDENCE / path.name), "Different fresh evidence: " + path.name)
    reports(job, out, paths, env)
    require(dependencies(project) == (packages, paths), "Dependency paths changed")
    replay.checked_report(EVIDENCE)
    print("Verified v1.1 with Lean. 15/15 labels, 67 main entries, 60 supporting entries.",
          summary["joint_audit_sha256"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory outside the checkout")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent certificate checks or modules")
    parser.add_argument("--threads", type=int, default=4, help="Lake build threads")
    parser.add_argument("--packages", type=Path, help="copy trusted, pinned external dependency builds")
    parser.add_argument("--no-cache", action="store_true", help="skip the explicit mathlib cache fetch")
    parser.add_argument("--reuse-core", type=Path, help="reuse a previous core with matching object hashes")
    args = parser.parse_args()
    if min(args.jobs, args.threads) < 1 or (args.reuse_core and (args.packages or args.no_cache)):
        parser.error("use positive counts and choose either a new or an existing core")
    run(args)


if __name__ == "__main__":
    main()
