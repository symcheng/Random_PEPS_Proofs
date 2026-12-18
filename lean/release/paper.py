"""Generate the exact 14-label review and validate the resulting Lean messages."""

from __future__ import annotations

import io
from contextlib import redirect_stdout
import json
import re
import subprocess

from common import LEAN, coverage, main_map, parse_axioms, require, table


def report_source():
    names = [n for group in main_map().values() for n in group]
    imports = ["Lean", *coverage.BASELINE_TARGETS, "PEPSProofs.CheckerboardJointComplexity",
               "PEPSProofs.CheckerboardProfilePrices", "ThroughSeven"]
    start = "".join("import " + n + "\n" for n in imports)
    selected = ",\n    ".join("``" + n for n in names)
    return start + """
open Lean Elab Command

-- The paper form fixes the order of the quantifiers, including the
-- choice of constants before the dimensions of the torus and protocol.
example : PEPSProofs.ReadoutBorn.CheckerboardPaperStatement :=
  PEPSProofs.ReadoutBorn.checkerboard_joint_paper

set_option maxHeartbeats 0 in
run_cmd do
  let entries : Array Name := #[
    """ + selected + """]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in entries do
    let decl ← getConstInfo n
    unless decl matches .thmInfo _ do throwError m!"Not a theorem {n}"
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a ↦ allowed.contains a) do
      throwError m!"Nonstandard axioms {n} {axioms}"
    logInfo m!"Axioms\\t{n}\\t{axioms}"
    logInfo m!"Statement {n}\\n{decl.type}\\nEndStatement"
    for dep in decl.getUsedConstantsAsSet do
      if (`PEPSProofs).isPrefixOf dep || (`_private.PEPSProofs).isPrefixOf dep then
        let info ← getConstInfo dep
        let kind := if info matches .thmInfo _ then "theorem" else "constant"
        logInfo m!"Edge\\t{n}\\t{dep}\\t{kind}"
  logInfo m!"Checked {entries.size} main-text declarations"

#print PEPSProofs.ReadoutBorn.CheckerboardPaperStatement
#print PEPSProofs.ReadoutBorn.CheckerboardPaperAt
"""


def parameter_source():
    # Reuse the existing definition and the definitional equality with the
    # paper statement. Do not weaken the instances to a cost-only claim.
    header, marker, _ = (LEAN / "AppendixReuseAudit.lean").read_text(encoding="utf-8").partition(
        "/-- ext:thm:checkerboardseven,")
    require(marker and "example : CheckerboardPaperStatement =" in header,
            "Missing exact specialization guard")
    return ("import PEPSProofs.CheckerboardProfilePrices\n" + header + "end PEPSProofs.AppendixReuse\n\n" + coverage.parameter_audit())


def check_result(text):
    require(not re.search(r"(^error:|: error[: (]|\bsorry(?:Ax)?\b)", text, re.M),
            "Failed Lean audit")


def read_report(text):
    check_result(text)
    mapping = main_map()
    declarations = [(label, name) for label, group in mapping.items() for name in group]
    expected = {name for _, name in declarations}
    axioms = {}
    edges = []
    # Lean may break a list across lines after a long declaration name.
    # Count the headers separately to reject truncated or malformed lists.
    audit_rows = re.findall(r"^Axioms\t(\S+)\t(\[[\w., \t\n]*\])$", text, re.M)
    require(len(audit_rows) == len(re.findall(r"^Axioms\t", text, re.M)),
            "Incomplete or malformed axiom list")
    for name, raw in audit_rows:
        require(name in expected and name not in axioms, f"Invalid axiom record for {name}")
        axioms[name] = parse_axioms(raw)
    for line in text.splitlines():
        if line.startswith("Edge\t"):
            _, name, dep, kind = line.split("\t")
            require(name in expected and kind in ("theorem", "constant") and
                    dep.startswith(("PEPSProofs.", "_private.PEPSProofs.")), f"Bad edge {line}")
            edges.append((name, dep, kind))
    types = re.findall(r"^Statement (\S+)\n(.+?)\nEndStatement$", text, re.M | re.S)
    require(set(axioms) == expected and set(n for n, _ in types) == expected and
            len(types) == len(expected) and
            f"Checked {len(expected)} main-text declarations" in text.splitlines(),
            "Incomplete main-text theorem audit")
    require(len(edges) == len(set(edges)) and {n for n, _, _ in edges} == expected,
            "Missing or duplicate direct references")
    return [(label, n, axioms[n]) for label, n in declarations], sorted(edges), dict(types)


def read_parameters(text):
    check_result(text)
    expected = set(coverage.parameter_cases())
    entries = {}
    for d, p, raw in re.findall(
        r"^PEPSProofs\.ReadoutBorn\.ParameterAudit\.case_(\d+)_(\d+) depends on axioms (\[.*?\])$",
        text, re.M
    ):
        key = (int(d), int(p))
        require(key not in entries, f"Repeated specialization {key}")
        entries[key] = parse_axioms(raw)
    require(len(entries) == 105 and set(entries) == expected and
            "Checked 105 distinct checkerboard paper instances" in text.splitlines(),
            "Incorrect checkerboard parameter set")
    return [(d, p, entries[d, p]) for d, p in sorted(entries)]


def write_tables(out, report, params):
    claims, edges, types = read_report(report)
    cases = read_parameters(params)
    table(out / "theorems.tsv", ("label", "declaration", "axioms"), claims)
    table(out / "direct-uses.tsv", ("declaration", "uses", "kind"), edges)
    table(out / "parameters.tsv", ("D", "p", "axioms"), cases)
    (out / "statements.md").write_text(
        "# Main-text statements in Lean\n\n" + "\n".join(
            f"## `{label}`\n\n" + "\n".join(
                f"### `{name}`\n\n```lean\n{types[name]}\n```\n" for name in names)
            for label, names in main_map().items()), encoding="utf-8")
    return len(claims), len(edges), len(cases)


def audit(out, env, flags):
    out.mkdir()
    logs = []
    for stem, make in (("Report", report_source), ("Parameter105", parameter_source)):
        source = make()
        (out / f"{stem}.lean").write_text(source, encoding="utf-8")
        result = subprocess.run([*flags, "--stdin"], cwd=LEAN, env=env,
                                input=source, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (out / f"{stem}.log").write_text(result.stdout, encoding="utf-8")
        require(result.returncode == 0, f"Lean failed on {stem}\n{result.stdout[-2200:]}")
        logs.append(result.stdout)
    counts = write_tables(out, *logs)
    print("Main declarations, direct references, parameter pairs", counts, flush=True)
    # Also exercise the project's standard combined coverage gate. Its existing
    # appendix checks do not enter the release's 14-label denominator.
    log = io.StringIO()
    with redirect_stdout(log):
        reviewed, main, appendix, n = coverage.audit(no_lean_memory_limit=True, certificate_env=env)
        coverage.print_report(reviewed, main, appendix, n)
    require(set(main) == set(main_map()) and "正文  14/14" in log.getvalue(), "Coverage mismatch")
    (out / "coverage.log").write_text(log.getvalue(), encoding="utf-8")
    (out / "labels.json").write_text(
        json.dumps(main_map(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
