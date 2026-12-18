"""Read Lean's 127-entry report and reconcile it with the joint axiom audit."""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
import tempfile

from common import STANDARD, parse_axioms, require, scan_code, sha, table
import paper

CHECKER = "PEPSProofs.ReadoutBorn.checkerboard_joint_paper"
DEFINITIONS = (
    "PEPSProofs.ReadoutBorn.CheckerboardPaperStatement",
    "PEPSProofs.ReadoutBorn.CheckerboardPaperAt",
    "PEPSProofs.LowCorner.Response",
    "PEPSProofs.Flagship.Paper.NormApproximation",
    "PEPSProofs.Flagship.Paper.ObservableApproximation",
)
LOG_DIGEST = "e383461b7203ba590d023fc2f17222fbd078f485eeb4867e019fbc0c35d71adc"
SOURCE_DIGEST = "66b4507276c92490e0735620a09b3377f965c4cb8c6781c9034c08c612e1bfc7"
COUNT_SOURCE = "15d467005d2518db28f27ac8a3d703e922ba1f7c6bc9e642a66aec665ed7e0d0"
COUNT_LOG = "15e07bde4f60d4a6eb5eb433ef9d2e35f21200143ffdd10ba241eda23d2990e8"
HEADER = ("declaration", "uses", "kind", "owner")


def parse(text, audited, trees, modules):
    """Parse in order, including Lean's wrapped axiom arrays and empty edge lists."""
    paper.check_result(text)
    raw, sep, defs = text.partition("Checked 127 audited declarations\n")
    require(sep and len(audited) == 127, "Incomplete declaration report")
    entries = re.split(r"^Axioms\t", raw, flags=re.M)
    require(entries.pop(0) == "" and len(entries) == len(audited), "Unexpected report length")
    types, edges, owners = {}, {}, {}
    for n, block in zip(audited, entries):
        begin, boundary, refs = block.partition("\nEndStatement\n")
        ax, title, ty = begin.partition("\nStatement " + n + "\n")
        key, tab, axs = ax.partition("\t")
        require(boundary and title and ty.strip() and tab and key == n and
                parse_axioms(axs) == audited[n], f"Mismatched report for {n}")
        types[n] = ty
        for line in refs.splitlines():
            marker, root, dep, kind, mod = line.split("\t")
            require(marker == "Edge" and root == n and dep and (n, dep) not in edges and
                    kind in ("theorem", "constant") and mod in modules, "Bad reference: " + line)
            require(owners.setdefault(dep, (kind, mod)) == (kind, mod), "Inconsistent owner " + dep)
            edges[n, dep] = (kind, mod)
        for dep, (depth, _, owner, kind) in trees[n].items():
            if depth == 1:
                require(edges.get((n, dep)) == (kind, owner), f"First step not in report: {n} → {dep}")
    chunks = re.split(r"(?=^def )", defs, flags=re.M)
    require(chunks.pop(0) == "" and len(chunks) == len(DEFINITIONS) and
            all(s.startswith("def " + name + " ") for s, name in zip(chunks, DEFINITIONS)),
            "Missing or misordered printed definitions")
    return types, [(n, dep, kind, mod) for (n, dep), (kind, mod) in edges.items()], chunks


def validated(evidence, audited, trees, modules, new_roots):
    """The independent report must retain all types and edges of the 65 reused roots."""
    for name in ("CountComparisons", "Report"):
        src = Path(__file__).with_name(name + ".lean")
        scan_code(src.read_text(encoding="utf-8"), src.name)
    counts = evidence / "CountComparisons.log"
    require(sha(Path(__file__).with_name("CountComparisons.lean")) == COUNT_SOURCE and
            sha(counts) == COUNT_LOG, "Changed low-dimensional enumeration check")
    lines = counts.read_text(encoding="utf-8").splitlines()
    expected = ["number_of_comparisons", "checkGrade_eq"]
    require(len(lines) == len(expected), "Incomplete comparison audit")
    for line, name in zip(lines, expected):
        prefix = f"'PEPSProofs.LowCorner.{name}' depends on axioms: "
        require(line.startswith(prefix) and parse_axioms(line[len(prefix):]) == ", ".join(sorted(STANDARD)),
                "Unexpected comparison theorem or axioms")
    log = (evidence / "Report.log").read_bytes()
    require(sha(Path(__file__).with_name("Report.lean")) == SOURCE_DIGEST and
            hashlib.sha256(log).hexdigest() == LOG_DIGEST, "Changed declaration report or source")
    types, edges, definitions = parse(log.decode("utf-8"), audited, trees, modules)
    _, old_edges, old_types = paper.read_report((evidence / "joint/paper/Report.log").read_text(encoding="utf-8"))
    reused = set(old_types) & types.keys()
    require(len(reused) == 65 and all(old_types[k] == types[k] for k in reused) and
            {e for e in old_edges if e[0] in reused} == {e[:3] for e in edges if e[0] in reused},
            "Types or references changed for a retained theorem")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "direct-uses.tsv"
        table(path, HEADER, edges)
        require(path.read_bytes() == (evidence / path.name).read_bytes(),
                "The direct-reference table does not match Report.log")
    types[CHECKER] += "\n\n" + "".join(definitions[:2]).strip()
    low, obs = new_roots
    types[low] += "\n\n" + "".join(definitions[2:]).strip()
    types[obs] += "\n\n" + definitions[-1].strip()
    return types, [e[:3] for e in edges]
