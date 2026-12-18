"""Make the two paper maps and the self-contained dependency explorer.

Run on evidence from a verified release. No web service or external font
is needed. Names printed in the compact map omit their namespace prefix.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

from common import LEAN, ROOT, TOOLS, SPIN_DIRS, require, rows, star, table
import paper
import refinements
from flagship import replay as flagship
from flagship.replay import main_map
from flagship.report import CHECKER
import map_render


# Use the same revision date on the two maps and in the reproducible ZIP.
MAP_DATE = map_render.MAP_DATE


# The selection is editorial. Demand a theorem-valued DIRECT edge in the
# Lean report for every displayed example, including the conditional case.
SELECTION = {
    "thm:A": (
        "Actual-prefix locality ⇒ norm", "由实际前缀局部性推得范数估计",
        "thmA", "nativePrefixArithmetic_probability", "Cavity"),
    "fd:thm:toruscontours": (
        "Norm and two responses", "范数估计和两类响应",
        "FrontierFive.torusContours", "torusContour_response_low", "Cavity"),
    "fd:thm:fivefull": (
        "Full torus at D = 5", "D = 5 全环面",
        "fiveFullTorus", "fiveFullLocalSectorEstimates", "FrontierGaussianLocalBounds"),
    "fd:thm:lowcorner": (
        "Three low-dimensional cases", "三组低维参数",
        "Flagship.Paper.lowCorner", "Flagship.lowCorner", "LowCornerTableCheck"),
    "fd:thm:fullfrontier": (
        "Low bond dimensions", "低键维的衰减与范数估计",
        "FrontierFive.fullFrontier", "fullObservables_fixedExteriorDecay", "FrontierUniformTrace"),
    "ext:thm:fullobservables": (
        "Four outputs except (2, 2)", "四项联合估计，除 (2, 2)",
        "Flagship.Paper.fullObservables", "Flagship.fullObservables", "UniformFrontierActual"),
    "ext:thm:sampler": (
        "Sparse Born sampling", "稀疏 Born 采样",
        "ReadoutBorn.bornSparseSampling", "bornSparseSampling_probability", "BornLogFromCrossRatio"),
    "ext:thm:densebath": (
        "Dense bath", "稠密环境下的采样",
        "ReadoutBorn.denseBath_countedSampler", "countedDenseBathSampler_of_logErrors", "BornTiltExterior"),
    "ext:thm:checkerboardsixqubits": (
        "Fixed and adaptive sampling", "棋盘格的固定与自适应采样",
        "ReadoutBorn.checkerboard_joint_paper", "checkerboard_joint_all_parameters", "CheckerboardSevenPolygonCertificate"),
    "bias:thm:constant": (
        "Constant bias", "常数偏置",
        "BiasConstant.fixed_bias", "fixed_bias_of_wick_and_size", "BiasConstantMeanInverse"),
    "thm:phase": (
        "Phase cancellation", "相位抵消",
        "thmPhase_torus", "phaseGaussian_signTail", "Sign"),
    "thm:invertiblegrouping": (
        "Gauges and paired sampling", "可逆规范、分组与配对采样",
        "GaugeGrouping.torusGaugeGrouping_fixed_sampling", "torusGaugeGrouping_fixed", "GaugeGroupingPackedReference"),
    "amp:thm:finitepowers": (
        "Amplitude at fixed powers", "任意固定幂次下的振幅障碍",
        "AmplitudeFinitePowers.finite_powers", "finite_powers_limits", "AmplitudeFinitePowersVolume"),
    "thm:striplog": (
        "Log norm per site", "单位格点的对数范数",
        "Circuit.stripArithmetic", "stripLogEval", "CircuitTransfer"),
    "thm:signedlocalproducts": (
        "Signed local products", "带符号的局域乘积之和",
        "SignedLocalProduct.signed_local_products", "native_conclusions_of_rectangle", "SignedLocalProductReduction"),
}


def selected_edges(mapping, edges):
    require(list(mapping) == list(SELECTION), "Changed paper order")
    found = []
    for label, (title, title_zh, name, lemma, target) in SELECTION.items():
        root = "PEPSProofs." + name
        require(root in mapping[label], f"Unreviewed entry in the overview {label}")
        matches = [dep for n, dep, kind in edges
                   if n == root and dep.endswith("." + lemma) and kind == "theorem"]
        require(len(matches) == 1, f"Expected a unique direct theorem {lemma} from {root}")
        found.append((label, title, title_zh, root, matches[0], "PEPSProofs." + target))
    return found


def review_positions():
    """Match the 15 label ranges to their rows in the local statement review."""
    main = flagship.index()
    require(list(main) == list(main_map()), "Theorem index order mismatch")
    review = (LEAN / "MAIN_THEOREMS.md").read_text(encoding="utf-8").splitlines()
    items = {}
    for row, (key, (start, end)) in enumerate(main.items(), 2):
        marker = f"[`{key}`, lines {start}–{end}](flagship/theorem_index.tsv#L{row})"
        matches = [i for i, line in enumerate(review, 1) if line.startswith(marker)]
        require(len(matches) == 1, f"Missing or duplicate statement review for {key}")
        items[key] = (start, end, matches[0])
    return items


def source_location(name, module):
    """Resolve the declaration in the owner module, with a 1-based line number."""
    if module in ("FlagshipPaper", "FlagshipResults"):
        rel = "flagship/" + module + ".lean"
    elif module in refinements.MODULES:
        rel = refinements.source(module).relative_to(LEAN).as_posix()
    else:
        rel = (module.replace(".", "/") if module.startswith("PEPSProofs.")
               else "StarCertificate/" + module) + ".lean"
    lines = (LEAN / rel).read_text(encoding="utf-8").splitlines()
    token = re.escape(name.split(".")[-1])
    pattern = re.compile(r"\btheorem\s+(?:[\w.]+\.)?" + token + r"(?![\w'])")
    found = [i for i, line in enumerate(lines, 1) if pattern.search(line)]
    require(len(found) == 1, f"Ambiguous or missing source for {name}")
    return "lean/" + rel, found[0]


# These groups are organized by proof file. They are separate from the
# fifteen main labels. An execution lemma is often downstream of a paper
# entry, so joining the two as if the paper entry called it would be wrong.
SUPPORT = {
    "Registers": ("Register programs and costs", "指令表与算术计费", "sampler"),
    "Grouping": ("Grouped sampling events", "分组采样的成功事件", "growing_sampling_event"),
    "SparseRates": ("Sparse sampling for real separation", "实数间距下的稀疏采样", "sparse_real"),
    "Measurement": ("Measurement circuits", "测量电路与输出分布", "dense_sampler_with_circuit"),
    "JointSampling": ("Checkerboard circuits", "棋盘格采样电路", "checkerboard_with_circuits"),
    "CostBounds": ("Polynomial bounds", "多项式上界", "five_outputs"),
    "SuccessEvents": ("Measurable success events", "可测成功事件", "fixed_bias_certified"),
}


def supporting_locations():
    require(set(SUPPORT) == set(refinements.names().values()), "Missing a supporting group")
    locations = {}
    for stem in SUPPORT:
        path = refinements.source(stem)
        lines = path.read_text(encoding="utf-8").splitlines()
        entries = [n for n, owner in refinements.names().items() if owner == stem]
        for i, line in enumerate(lines):
            m = re.match(r"theorem (\S+)", line)
            if not m:
                continue
            match = [n for n in entries if n.endswith("." + m[1])]
            require(len(match) == 1 and match[0] not in locations, f"Ambiguous entry {stem} {line}")
            end = next((j for j in range(i + 1, len(lines))
                        if lines[j] and not lines[j][0].isspace()), len(lines))
            code = "\n".join(lines[i:end]).rstrip()
            require(":= by" in code, f"Truncated supporting proof {match[0]}")
            locations[match[0]] = ("lean/" + path.relative_to(LEAN).as_posix(), i + 1, code)
    require(set(locations) == set(refinements.names()), "Missing supporting source")
    return locations


def supporting_index(folder, entries):
    reviewed = refinements.names()
    proof = rows(folder / "theorems.tsv")
    require([(r["declaration"], r["module"]) for r in proof] == list(reviewed.items()) and
            all(entries[r["declaration"]]["axioms"] == r["axioms"] for r in proof),
            "Supporting theorem list differs from the audit")
    groups = []
    for stem, (en, zh, sample) in SUPPORT.items():
        group = [entries[n] for n, owner in reviewed.items() if owner == stem]
        chosen = [x["n"] for x in group if x["n"].endswith("." + sample)]
        require(len(chosen) == 1, "Missing example for " + stem)
        groups.append({"key": "support:" + stem, "title": [en, zh], "sample": chosen[0],
                       "lemma": SUPPORT_REFERENCES[stem][0],
                       "source": refinements.source(stem).read_text(encoding="utf-8"),
                       "entries": group})
    return groups


def collect(evidence):
    """Join Lean's complete first hops and 127 shortest-path trees from the joint audit."""
    joint = evidence / "joint"
    src = joint / "paper"
    mapping = main_map()
    labels_by_name = flagship.mapping()
    reviews = review_positions()
    summary, axioms, trees, totals, types, edges = flagship.checked_report(evidence)
    selected = selected_edges(mapping, edges)
    names, index = [], {}

    def intern(name):
        if name not in index:
            index[name] = len(names)
            names.append(name)
        return index[name]

    entries = {}
    reached = defaultdict(set)
    support_locations = supporting_locations()
    for root, tree in trees.items():
        positions = {key: i for i, key in enumerate(tree)}
        nodes = []
        for key, (depth, via, owner, kind) in tree.items():
            nodes.append([intern(key), intern(owner), -1 if via == "-" else positions[via],
                          depth, int(kind == "theorem")])
            reached[root].add(owner)
        if root in labels_by_name:
            source = source_location(root, tree[root][2])
        else:
            source = support_locations[root][:2]
        entry = {"n": root, "axioms": axioms[root], "type": types[root], "source": source,
                 "direct": [], "nodes": nodes, "count": totals[root][0]}
        if root in labels_by_name:
            entry["label"] = labels_by_name[root]
        entries[root] = entry
    for name, dep, kind in edges:
        entries[name]["direct"].append([intern(dep), int(kind == "theorem")])
    hit = reached[CHECKER]
    patterns = [t.prefix + "Witness" for t in star.STARS.values()]
    patterns.extend("PEPSProofs." + p + "." for p in SPIN_DIRS)
    patterns.extend(["PEPSProofs.CheckerboardSevenPolygonCertificate", "ThroughEight",
                     "PEPSProofs.CheckerboardEightVerified"])
    require(all(any(m.startswith(key) for m in hit) for key in patterns),
            "An illustrated checkerboard family is missing")
    stars = rows(joint / "tables.tsv")
    require([s["star"] for s in stars] == list(star.STARS)
            and sum(int(s["rows"]) for s in stars) == 211281, "Unexpected star table")
    pars = paper.read_parameters((src / "Parameter105.log").read_text(encoding="utf-8"))
    labels = []
    for key, en, zh, root, dep, target in selected:
        entry = entries[root]
        points = [i for i, node in enumerate(entry["nodes"]) if names[node[1]] == target]
        require(points, f"Unreachable example module {target}")
        chain = trace(entry["nodes"], points[0])
        require(len(chain) >= 3 and names[chain[1][0]] == dep and all(n[4] for n in chain),
                f"The selected path should consist of theorem references starting with {dep}")
        labels.append({"key": key, "title": [en, zh], "sample": root, "lemma": dep,
                       "lines": reviews[key][:2], "review": reviews[key][2],
                       "example": points[0], "entries": [entries[n] for n in mapping[key]]})
    support = supporting_index(evidence / "refinements", entries)
    inventory = {k: summary[k] for k in ("modules", "declarations", "theorems", "private_theorems")}
    return {"labels": labels, "support": support, "names": names, "checker": CHECKER,
            "patterns": patterns, "tables": stars, "pars": pars, "inventory": inventory}


def trace(nodes, idx):
    path = []
    while idx >= 0:
        path.append(nodes[idx])
        idx = nodes[idx][2]
    return list(reversed(path))


def examples(data):
    """Keep a short, legible reference chain for each label without JavaScript."""
    lines = ["# Fifteen paths through the Lean proofs", "",
             "Each list starts at a reviewed entry. Each theorem directly references the next",
             "in its type or proof. Each path is a shortest witness to the final project module.",
             "It illustrates one part of the result. See the [statement review](lean/MAIN_THEOREMS.md)",
             "for all clauses and the [explorer](DEPENDENCIES.html) for other paths.", ""]
    for i, row in enumerate(data["labels"], 1):
        entry = next(n for n in row["entries"] if n["n"] == row["sample"])
        lines.extend([f"## {i}. {row['title'][0]}", "",
                      f"[`{row['key']}`](lean/MAIN_THEOREMS.md#L{row['review']})", ""])
        for n, m, _, depth, _ in trace(entry["nodes"], row["example"]):
            name, mod = data["names"][n], data["names"][m]
            path, num = source_location(name, mod)
            lines.append(f"{depth + 1}. [`{name}`]({path}#L{num})")
        lines.append("")
    return "\n".join(lines)


# A supporting row shows one audited direct reference. Some are
# definitions in the statement of the result, not theorem citations.
SUPPORT_REFERENCES = {
    "Registers": ("PEPSProofs.Circuit.Builds", 0),
    "Grouping": ("PEPSProofs.GaugeGrouping.torusGaugeGrouping_growing", 1),
    "SparseRates": ("PEPSProofs.ReadoutBorn.sparse_with_circuit", 1),
    "Measurement": ("PEPSProofs.ReadoutBorn.denseBath_countedSampler", 1),
    "JointSampling": ("PEPSProofs.ReadoutBorn.checkerboard_joint_paper", 1),
    "CostBounds": ("PEPSProofs.FrontierFive.fiveObservableCostBound", 0),
    "SuccessEvents": ("PEPSProofs.BiasConstant.fixed_bias", 1),
}


def overview_rows(data):
    """Validate both complete indexes and the kind of every illustrated edge."""
    main = main_map()
    owners = refinements.names()
    expected = {**main, **{"support:" + stem: [n for n, m in owners.items() if m == stem]
                           for stem in SUPPORT}}
    require(set(owners.values()) == set(SUPPORT) == set(SUPPORT_REFERENCES),
            "Missing supporting group or example")
    require([g["key"] for g in data.get("labels", [])] == list(main) and
            [g["key"] for g in data.get("support", [])] == ["support:" + k for k in SUPPORT],
            "Missing, duplicate or reordered overview group")
    for row in data["labels"] + data["support"]:
        key, sample = row["key"], row["sample"]
        entries = row["entries"]
        require([e["n"] for e in entries] == list(expected[key]) and sample in expected[key],
                f"Incorrect overview entries for {key}")
        if key in main:
            dep, theorem = row["lemma"], 1
        else:
            dep, theorem = SUPPORT_REFERENCES[key.removeprefix("support:")]
        entry = next(e for e in entries if e["n"] == sample)
        kinds = [kind for i, kind in entry["direct"] if data["names"][i] == dep]
        require(kinds == [theorem], f"Missing or misclassified reference {sample} → {dep}")
        yield row, dep, "theorem" if theorem else "constant"


def overview(data, zh=False):
    return map_render.overview(data, list(overview_rows(data)), zh)


def explorer(data):
    template = (TOOLS / "explorer.html.in").read_text(encoding="utf-8")
    marker = "/*EMBED_PROOF_INDEX*/"
    require(template.count(marker) == 1, "Invalid explorer template")
    # Avoid interpreting a Lean name or a printed proposition as HTML.
    payload = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("<", "\\u003c")
    return template.replace(marker, payload)


def write(evidence, out):
    data = collect(evidence)
    table(out / "ENTRY_POINTS.tsv",
          ("label", "tex_first", "tex_last", "declaration", "source", "line", "axioms"),
          ((row["key"], *row["lines"], entry["n"], *entry["source"], entry["axioms"])
           for row in data["labels"] for entry in row["entries"]))
    table(out / "SUPPORTING.tsv", ("module", "declaration", "source", "line", "axioms"),
          ((row["key"].removeprefix("support:"), entry["n"], *entry["source"], entry["axioms"])
           for row in data["support"] for entry in row["entries"]))
    for name, contents in [("DEPENDENCIES.svg", overview(data)),
                           ("DEPENDENCIES-zh.svg", overview(data, zh=True)),
                           ("DEPENDENCIES.html", explorer(data)), ("PROOF_PATHS.md", examples(data))]:
        (out / name).write_bytes(contents.encode("utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new output directory")
    parser.add_argument("--evidence", type=Path, default=ROOT / "evidence")
    args = parser.parse_args()
    args.output.mkdir()
    write(args.evidence, args.output)
