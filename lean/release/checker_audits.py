"""Replay the 358 checkerboard audits with the project's prebuilt LEAN_PATH.

From the Lean project run
    python3 -B release/checker_audits.py --out NEWDIR --jobs 8
    python3 -B release/checker_audits.py --out NEWDIR --verify

The second command checks the recorded logs and tables against the sources
using only Python. The edges are the direct uses required by the Lean audits.
They retain the names and ordering written in the audit files.
"""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
FLAGS = ("-j2", "-s", "65536", "-DwarningAsError=true", "-DrelaxedAutoImplicit=false")
SPIN = "CheckerboardSevenSpinParentsAudit.lean"
BINARY = "CheckerboardBinaryPaperAudit.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AXIOM = re.compile(r"'([\w.']+)' (?:depends on axioms:\s*\[([\w.,\s]+)\]|"
                   r"does not depend on any axioms)\n")
ENV = re.compile(r"Checked axioms for ([1-9][0-9]*) PEPSProofs theorem declarations\n")
# Each triple counts audit files, printed declarations and required direct uses.
TOTALS = {
    "Shared": (7, 400, 606), "D9": (45, 230, 487), "Scaled": (9, 186, 326),
    "Direct": (10, 77, 150), "Six": (1, 97, 203), "Seven": (243, 1442, 4557),
    "Eight": (42, 181, 522), "Spin": (1, 1, 22507),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Audit(NamedTuple):
    file: str
    source: bytes
    group: str
    imports: list
    names: list
    edges: list
    environment: bool
    confirmation: str


def group(name):
    if name == SPIN:
        return "Spin"
    if name.startswith(("CheckerboardNine", "CheckerboardBinary")):
        return "D9"
    if name.startswith("CheckerboardScale"):
        return "Scaled"
    return next((g for g in ("Seven", "Eight", "Direct", "Six")
                 if name.startswith("Checkerboard" + g)), "Shared")


def spin_rows(code):
    # This orbit table is checked in. No generated blocks or project Python imports are needed.
    table = (ROOT / "PEPSProofs/ReadoutWickEightSixData.lean").read_text(encoding="utf-8")
    rows = ast.literal_eval("[" + table.split("#[", 1)[1].split("]\n", 1)[0] + "]")
    reps = [tuple(rep) for rep, _, _ in rows]
    sizes = [size for _, _, size in rows]
    require(len(rows) == 148 and reps == sorted(set(reps)) and min(sizes) > 0
            and sum(sizes) == 37577, "Invalid spin orbit table")
    edges = [(name, dep) for name, deps in re.findall(r"\(``(\w+), \[([^\]]+)\]\)", code)
             for dep in re.findall(r"``(\w+)", deps)]
    require(len(edges) == 11 and "if n < m ∨ (n = m ∧ a ≤ b) then" in code,
            "Unexpected spin checks")
    pairs = []
    for a, m in enumerate(sizes):
        parent = f"spinParent{a:03}"
        edges.extend([("spinParents", parent), (parent, "pairCheck_of_blocks"),
                      (parent, f"SpinBlocks.leftOk{a:03}")])
        for b, n in enumerate(sizes):
            if n < m or (n == m and a <= b):
                proof = f"SpinBlocks.blocks{a:03}_{b:03}"
                edges.extend([(parent, proof), (parent, f"SpinBlocks.rightOk{b:03}")])
                pairs.append((a, b, n, (n + 7) // 8, parent, proof))
    totals = len(pairs), sum(p[2] for p in pairs), sum(p[3] for p in pairs)
    require(totals == (11026, 1975004, 247296), "Wrong spin pair, term or block count")
    return edges, pairs


def catalog():
    """Read one snapshot, including every named check and its expected final message."""
    paths = sorted(ROOT.glob("Checkerboard*Audit.lean"))
    require(len(paths) == 358 and {SPIN, BINARY} <= {p.name for p in paths},
            "Expected all 358 checkerboard audit sources")
    audits = []
    for path in paths:
        name = path.name
        require(re.fullmatch(r"Checkerboard\w*Audit\.lean", name), "Invalid audit file name")
        source = path.read_bytes()
        code = re.sub(r"(?m)^\s*--.*$", "", source.decode("utf-8"))
        imports = re.findall(r"^import (.+)$", code, re.M)
        require(len(set(imports)) == len(imports) >= 2 and "Lean" in imports
                and all(m == "Lean" or re.fullmatch(r"PEPSProofs\.[\w.]+", m) for m in imports),
                name + " missing or unexpected imports")
        names = re.findall(r"^#print axioms ([\w.']+)$", code, re.M)
        require(names and len(set(names)) == len(names) == code.count("#print axioms")
                and "Lean.collectAxioms" in code and "getUsedConstantsAsSet" in code,
                name + " missing or duplicate checks")
        environment = "(← getEnv).constants" in code
        if name == SPIN:
            require(names == ["certifiedSpinChecks"], name)
            names = ["PEPSProofs.ReadoutBorn.CheckerboardSeven.certifiedSpinChecks"]
            edges, pairs = spin_rows(code)
            confirmation = "Checked 148 spin parents, 11026 direct pairs, 1975004 terms, 247296 blocks"
        elif name == BINARY:
            require(names == ["joint_paper"] and "info.getUsedConstantsAsSet.contains dep" in code, name)
            names = ["PEPSProofs.ReadoutBorn.CheckerboardNine.joint_paper"]
            body = code.partition("let deps := [")[2].partition("]")[0]
            edges = [("joint_paper", dep) for dep in re.findall(r"``(\w+)", body)]
            require(len(edges) == 6, name + " expected six dependencies")
            confirmation = "Checked joint_paper axioms and 6 direct dependencies"
        else:
            edges = re.findall(r"\(``([\w.']+), ``([\w.']+)\)", code)
            require(len(edges) == code.count("(``") and "for (src, dst) in edges do" in code
                    and "unless d.getUsedConstantsAsSet.contains dst do" in code,
                    name + " unexpected direct dependency checks")
            if not environment:
                body = code.partition("let names := [")[2].partition("]")[0]
                require(re.findall(r"``([\w.']+)", body) == names, name + " axiom targets")
            msg = re.findall(r'^  logInfo m!"(Checked \{edges.length\} direct dependencies .*?)"$',
                             code, re.M)
            require(len(msg) == 1, name + " missing final check")
            confirmation = msg[0].replace("{edges.length}", str(len(edges)))
        require(edges and len(set(edges)) == len(edges), name + " missing or duplicate edges")
        audits.append(Audit(name, source, group(name), imports, names, edges, environment, confirmation))
    for category, expected in TOTALS.items():
        files = [a for a in audits if a.group == category]
        actual = len(files), sum(len(a.names) for a in files), sum(len(a.edges) for a in files)
        require(actual == expected, f"{category} expected {expected}, got {actual}")
    require(len({n for a in audits for n in a.names}) == 2537
            and sum(a.environment for a in audits) == 349, "Wrong checkerboard coverage")
    return audits, pairs


def check_log(audit, raw):
    """Consume the entire log in source order, including wrapped axiom lists."""
    data = raw.decode("utf-8")
    pos, entries, count = 0, [], ""
    for name in audit.names:
        match = AXIOM.match(data, pos)
        require(match and match[1] == name, audit.file + " expected axiom report for " + name)
        axioms = [s.strip() for s in match[2].split(",")] if match[2] else []
        require(set(axioms) <= STANDARD and len(set(axioms)) == len(axioms),
                audit.file + " invalid axioms for " + name)
        entries.append((audit.file, name, ",".join(axioms)))
        pos = match.end()
    if audit.environment:
        match = ENV.match(data, pos)
        require(match, audit.file + " missing theorem scan")
        count, pos = match[1], match.end()
    require(data[pos:] == audit.confirmation + "\n", audit.file + " incorrect final check")
    return entries, count


def log_name(audit):
    return Path(audit.file).stem + ".log"


def tsv(header, rows):
    return (header + "\n" + "".join("\t".join(map(str, row)) + "\n" for row in rows)).encode()


def reports(audits, pairs, logs):
    failures = [f"{a.file} exited {logs[log_name(a)][0]}" for a in audits if logs[log_name(a)][0]]
    require(not failures, "\n".join(failures))
    seen = {}
    summaries, entries, receipts = [], [], []
    for audit in audits:
        status, raw = logs[log_name(audit)]
        claims, count = check_log(audit, raw)
        for _, name, axioms in claims:
            values = frozenset(axioms.split(","))
            require(seen.setdefault(name, values) == values, "Inconsistent axiom reports for " + name)
        entries.extend(claims)
        source_hash = hashlib.sha256(audit.source).hexdigest()
        summaries.append((audit.file, audit.group, len(claims), len(audit.edges), count, source_hash))
        receipts.append((audit.file, source_hash, hashlib.sha256(raw).hexdigest(), status, len(claims)))
    edges = ((a.file, src, dep) for a in audits for src, dep in a.edges)
    return {
        "checker-audits.tsv": tsv("file\tgroup\tproofs\tdirect_edges\tenvironment_theorems\tsha256",
                                  summaries),
        "checker-axioms.tsv": tsv("file\tdeclaration\taxioms", entries),
        "checker-edges.tsv": tsv("audit\tdeclaration\trequired_direct_dependency", edges),
        "spin-pairs.tsv": tsv("a\tb\tterms\tblocks\tparent_lemma\tmoments_lemma", pairs),
        "receipts.tsv": tsv("file\tsha256\tlog_sha256\texit_code\tentries", receipts),
    }


def verify(out: Path):
    """Check archived evidence, including exact membership, row order and hashes."""
    audits, pairs = catalog()
    directory = out / "logs"
    require({p.name for p in directory.iterdir()} == {log_name(a) for a in audits},
            "Missing or unexpected checkerboard logs")
    logs = {log_name(a): (0, (directory / log_name(a)).read_bytes()) for a in audits}
    for name, expected in reports(audits, pairs, logs).items():
        require((out / name).read_bytes() == expected, name + " differs from sources or logs")


def execute(audit):
    # The isolated current directory also needs the project's toolchain selection.
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / audit.file).write_bytes(audit.source)
        (Path(work) / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        return subprocess.run(["lean", *FLAGS, audit.file], cwd=work, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def replay(out, jobs):
    require(jobs > 0, "--jobs must be positive")
    require(not out.exists(), "--out must be a new directory")
    audits, pairs = catalog()
    paths = [Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    require(paths and all(p.is_absolute() for p in paths), "Set an absolute LEAN_PATH first")
    imports = {m for a in audits for m in a.imports if m != "Lean"}
    for module in sorted(imports):
        obj = Path(*module.split(".")).with_suffix(".olean")
        require(any((p / obj).is_file() for p in paths), "Build the imported module " + module)
    out.mkdir(parents=True)
    (out / "logs").mkdir()
    logs = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, (audit, result) in enumerate(zip(audits, pool.map(execute, audits)), 1):
            logs[log_name(audit)] = result.returncode, result.stdout
            if i % 20 == 0 or i == len(audits):
                print(f"Completed {i}/{len(audits)} Lean processes", flush=True)
    # Publish only validated output. Unexpected diagnostics can contain local paths.
    tables = reports(audits, pairs, logs)
    for name, (_, raw) in logs.items():
        (out / "logs" / name).write_bytes(raw)
    for name, raw in tables.items():
        (out / name).write_bytes(raw)
    verify(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1, help="number of independent Lean processes")
    parser.add_argument("--verify", action="store_true", help="check existing evidence without running Lean")
    args = parser.parse_args()
    try:
        if args.verify:
            verify(args.out)
        else:
            replay(args.out, args.jobs)
    except OSError as error:
        parser.error(error.strerror)
    except ValueError as error:
        parser.error(str(error))
    print("Verified 358 checkerboard audit logs, 2614 axiom reports and 29358 required direct uses.")


if __name__ == "__main__":
    main()
