"""Reconstruct the 73 identical output files from the four flagship workers."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flagship import replay
from common import ROOT, require


def reconstruct(evidence, output=None):
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        job = tmp / "input"
        replay.prepare(evidence, job)
        summary = replay.check(evidence, job, evidence)
        raw = replay.expand_audit((evidence / "audit-delta.tsv").read_text(encoding="utf-8"), evidence, job)
        logs = tmp / "logs"
        logs.mkdir()
        records = {
            "AuditAll.log": raw.encode("utf-8"),
            "Parameter105.log": (evidence / "joint/paper/Parameter105.log").read_bytes(),
            "compiled.sha256": (evidence / "compiled.sha256").read_bytes(),
        }
        fields = ("lean", "sources_sha256", "compiled_sha256", "commands")
        build = {k: summary[k] for k in fields}
        records["build.json"] = (json.dumps(build, indent=2) + "\n").encode("utf-8")
        for stem in set(replay.refinements.names().values()):
            name = stem + ".log"
            owners = [evidence / stage / name for stage in ("project", "joint", "refinements")]
            original, = [f for f in owners if f.is_file()]
            records[name] = original.read_bytes()
        # Successful compilations without diagnostics wrote zero-byte logs.
        for stem in json.loads((job / "plan.json").read_text(encoding="utf-8")):
            records.setdefault(stem + ".log", b"")
        for name, data in records.items():
            (logs / name).write_bytes(data)
        require(replay.collect(evidence, job, logs, tmp / "rebuilt") == summary,
                "Worker logs disagree with the publication summary")
        if output is not None:
            shutil.copytree(logs, output)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", nargs="?", type=Path, help="optional new directory for the original files")
    args = p.parse_args()
    reconstruct(ROOT / "evidence", args.output)
    print("Verified the 73 output files shared by the four audited runs.")
