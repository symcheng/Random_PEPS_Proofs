"""Make the two paper maps and the self-contained dependency explorer.

Run on evidence from a verified release. No web service or external font
is needed. Names printed in the compact map omit their namespace prefix.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import date
from html import escape
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

from common import LEAN, ROOT, TOOLS, SPIN_DIRS, VERSION, coverage, main_map, require, rows, star, table
import paper
import refinements
import routes


# Use the same revision date on the two maps and in the reproducible ZIP.
MAP_DATE = date(2026, 12, 18)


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
    "fd:thm:fullfrontier": (
        "Low bond dimensions", "低键维的衰减与范数估计",
        "FrontierFive.fullFrontier", "fullObservables_fixedExteriorDecay", "FrontierUniformTrace"),
    "ext:thm:fullobservables": (
        "Four simultaneous outputs", "四个局域量的联合估计",
        "FrontierFive.fullObservables", "fullObservables_of_exteriorDecay", "FixedObservableUniformProjectedNorm"),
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

CHECKER = "PEPSProofs.ReadoutBorn.checkerboard_joint_paper"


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
    """Match the 14 label ranges to their rows in the local statement review."""
    main, _ = coverage.theorem_ranges(coverage.INDEX.read_text(encoding="utf-8"))
    require(list(main) == list(main_map()), "Theorem index order mismatch")
    review = (LEAN / "MAIN_THEOREMS.md").read_text(encoding="utf-8").splitlines()
    items = {}
    for row, (key, (start, end)) in enumerate(main.items(), 2):
        marker = f"[`{key}`, lines {start}–{end}](theorem_index.tsv#L{row})"
        matches = [i for i, line in enumerate(review, 1) if line.startswith(marker)]
        require(len(matches) == 1, f"Missing or duplicate statement review for {key}")
        items[key] = (start, end, matches[0])
    return items


def source_location(name, module):
    """Resolve the declaration in the owner module, with a 1-based line number."""
    rel = (module.replace(".", "/") if module.startswith("PEPSProofs.")
           else "StarCertificate/" + module) + ".lean"
    lines = (LEAN / rel).read_text(encoding="utf-8").splitlines()
    token = re.escape(name.split(".")[-1])
    pattern = re.compile(r"\btheorem\s+(?:[\w.]+\.)?" + token + r"(?![\w'])")
    found = [i for i, line in enumerate(lines, 1) if pattern.search(line)]
    require(len(found) == 1, f"Ambiguous or missing source for {name}")
    return "lean/" + rel, found[0]


# These groups are organized by proof file. They are separate from the
# fourteen main labels. An execution lemma is often downstream of a paper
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


def supporting_index(folder, intern):
    locations = supporting_locations()
    reviewed = refinements.names()
    proof = rows(folder / "theorems.tsv")
    require([(r["declaration"], r["module"]) for r in proof] == list(reviewed.items()),
            "Supporting theorem list differs from the audit")
    modules = (folder / "modules.txt").read_text(encoding="utf-8").splitlines()
    trees, totals = routes.read_paths((folder / "Paths.log").read_text(encoding="utf-8"),
                                     set(modules), reviewed)
    groups = []
    for stem, (en, zh, sample) in SUPPORT.items():
        entries = []
        for row in proof:
            if row["module"] != stem:
                continue
            n = row["declaration"]
            path, line, text = locations[n]
            tree = trees[n]
            positions = {key: i for i, key in enumerate(tree)}
            nodes = [[intern(key), intern(owner), -1 if via == "-" else positions[via],
                      depth, int(kind == "theorem")]
                     for key, (depth, via, owner, kind) in tree.items()]
            require(tree[n][2] == stem, "Unexpected supporting module for " + n)
            # Paths.lean retains just the first shortest route to each module.
            # Its first hops are examples, never an exhaustive direct-use list.
            first = [[idx, kind] for idx, _, _, depth, kind in nodes if depth == 1]
            entries.append({"n": n, "source": [path, line], "type": text, "nodes": nodes,
                            "direct": first, "count": totals[n][0], "axioms": row["axioms"]})
        chosen = [x["n"] for x in entries if x["n"].endswith("." + sample)]
        require(len(chosen) == 1, "Missing example for " + stem)
        groups.append({"key": "support:" + stem, "title": [en, zh], "sample": chosen[0],
                       "source": refinements.source(stem).read_text(encoding="utf-8"),
                       "entries": entries})
    return groups


def collect(evidence):
    """Join the report and the BFS trees. Paths use local integer parent indexes."""
    joint = evidence / "joint"
    src = joint / "paper"
    mapping = main_map()
    reviews = review_positions()
    raw = (src / "Report.log").read_text(encoding="utf-8")
    claims, edges, types = paper.read_report(raw)
    full_checker = raw.rpartition("Checked 66 main-text declarations\n")[2].strip()
    for name in ("CheckerboardPaperStatement", "CheckerboardPaperAt"):
        require("def PEPSProofs.ReadoutBorn." + name + " " in full_checker, f"Missing {name}")
    selected = selected_edges(mapping, edges)
    totals = {t["root"]: t for t in rows(joint / "reachability.tsv")}
    names, index = [], {}

    def intern(name):
        if name not in index:
            index[name] = len(names)
            names.append(name)
        return index[name]

    entries = {}
    for label, root, axs in claims:
        require(totals[root]["label"] == label, "Mismatched path label")
        entries[root] = {"n": root, "label": label, "axioms": axs, "type": types[root],
                         "direct": [], "nodes": [], "count": int(totals[root]["declarations"])}
    for name, dep, kind in edges:
        entries[name]["direct"].append([intern(dep), int(kind == "theorem")])
    positions = defaultdict(dict)
    reached = defaultdict(set)
    for row in rows(joint / "paths.tsv"):
        root, name, via, mod = (row[k] for k in ("root", "name", "via", "module"))
        pos, nodes = positions[root], entries[root]["nodes"]
        depth = int(row["depth"])
        require(name not in pos and row["label"] == entries[root]["label"], "Invalid path")
        parent = -1 if via == "-" else pos[via]
        require((parent < 0 and depth == 0 and name == root and not pos) or
                (parent >= 0 and depth == nodes[parent][3] + 1), "Invalid path depth")
        pos[name] = len(nodes)
        nodes.append([intern(name), intern(mod), parent, depth, int(row["kind"] == "theorem")])
        reached[root].add(mod)
    for root, entry in entries.items():
        entry["source"] = source_location(root, names[entry["nodes"][0][1]])
        if root == CHECKER:
            entry["type"] += "\n\n" + full_checker
        require(len(entry["nodes"]) == int(totals[root]["retained"])
                and len(reached[root]) == int(totals[root]["modules"]), f"Partial path set {root}")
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
    support = supporting_index(evidence / "refinements", intern)
    return {"labels": labels, "support": support, "names": names, "checker": CHECKER,
            "patterns": patterns, "tables": stars, "pars": pars}


def trace(nodes, idx):
    path = []
    while idx >= 0:
        path.append(nodes[idx])
        idx = nodes[idx][2]
    return list(reversed(path))


def examples(data):
    """Keep a short, legible reference chain for each label without JavaScript."""
    lines = ["# Fourteen paths through the Lean proofs", "",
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


# A supporting row shows one first hop retained by Paths.lean. Some are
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
    """Standalone bilingual print map. Each mark links to one audited root."""
    def tr(en, cn):
        return cn if zh else en

    lines = list(overview_rows(data))
    n_main = len(data["labels"])
    n_entries = sum(len(g["entries"]) for g in data["labels"])
    n_support = sum(len(g["entries"]) for g in data["support"])
    n_direct = sum(len(e["direct"]) for g in data["labels"] for e in g["entries"])
    n_cases = len(data["pars"])
    tables = data["tables"]
    integers = sum(int(t["rows"]) for t in tables)
    title = tr("Main-text theorem dependencies", "正文定理依赖图")
    guide = tr("Each mark opens a Lean entry in the offline explorer. The dark mark matches the example in that row.",
               "每格对应一个 Lean 入口。深色格是本行示例，在浏览器里点击任一格可打开离线交互图。")
    desc = tr(f"{n_main} theorem labels, {n_entries} main entries and {n_support} supporting results. ",
              f"{n_main} 条正文定理，{n_entries} 个正文入口，{n_support} 条辅助结论。") + guide
    width, top, row_h, extra_h = 1760, 244, 76, 86
    cert_y = top + n_main * row_h
    support_y = cert_y + 252
    sub_top = support_y + 176
    foot = sub_top + len(data["support"]) * extra_h
    height = foot + 154
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" lang="{tr("en", "zh-CN")}" '
           'role="group" aria-labelledby="title desc">',
           f'<title id="title">{escape(title)}</title><desc id="desc">{escape(desc)}</desc>',
           '<style>text{font-family:Arial,"PingFang SC","Noto Sans CJK SC",sans-serif}'
           '.mono{font-family:Menlo,Consolas,"DejaVu Sans Mono",monospace}'
           'a{cursor:pointer}a:hover .mark,a:focus .mark{fill:#112a42;stroke:#112a42;stroke-width:2}'
           'a:hover .root,a:focus .root{text-decoration:underline}</style>']
    navy, ink, muted = "#102d43", "#173649", "#475f70"
    teal, indigo = "#006d68", "#584596"

    def rect(x, y, w, h, fill, r=0, cls=""):
        style = f' class="{cls}"' if cls else ""
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}"{style}/>')

    def txt(x, y, content, size=18, color=ink, bold=400, cls="normal", anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" class="{cls}" fill="{color}" '
                   f'font-weight="{bold}" text-anchor="{anchor}">{escape(str(content))}</text>')

    def headings(y, supporting):
        rect(0, y, width, 52, "#efedf9" if supporting else "#e7eff3")
        cols = [(52, tr("PROOF FILE", "辅助证明文件") if supporting else tr("MANUSCRIPT", "论文定理")),
                (474, tr("RESULTS", "结论数") if supporting else tr("ENTRIES", "入口数")),
                (810, tr("SELECTED RESULT", "辅助结论示例") if supporting else tr("LEAN ENTRY", "Lean 入口示例")),
                (1262, tr("FIRST STEP ON A PATH", "已核验路径的首步") if supporting
                 else tr("DIRECT THEOREM REFERENCE", "直接引用的引理或定理"))]
        for x, label in cols:
            txt(x, y + 33, label, 17, indigo if supporting else navy, 700)

    def draw_row(index, y, line, supporting=False):
        row, dep, kind = line
        key, root = row["key"], row["sample"]
        count = len(row["entries"])
        accent = indigo if supporting else teal
        pale = "#b4aed5" if supporting else "#8cc7c2"
        face = "#f4f8fa" if index % 2 else "#fff"
        h = extra_h if supporting else row_h
        mid = y + h // 2
        svg.append(f'<g data-key="{escape(key)}" data-count="{count}" data-kind="{kind}" '
                   f'data-reference="{escape(dep)}"><title>{escape(root)} → {escape(dep)}</title>')
        rect(0, y, width, h, face)
        ident = chr(65 + index) if supporting else f"{index+1:02d}"
        rect(50, mid - 18, 40, 36, accent, 5)
        txt(70, mid + 6, ident, 18, "#fff", 700, "mono", "middle")
        txt(109, mid - 5, row["title"][int(zh)], 19, ink, 700)
        desc = key.removeprefix("support:") + ".lean" if supporting else key
        txt(109, mid + 19, desc, 16, muted, 400, "mono")
        txt(500, mid + 7, count, 21, accent, 700, "mono", "end")
        # The order of the marks matches the tables and the entry selector.
        for j, entry in enumerate(row["entries"]):
            name = entry["n"]
            x = 522 + 12 * j
            selected = name == root
            svg.append(f'<a href="DEPENDENCIES.html#{escape(key)}/{escape(name)}" '
                       f'aria-label="{escape(name)}"><title>{escape(name)}</title>')
            rect(x - 2, mid - 23, 12, 46, "transparent")
            r = 17 if selected else 10
            rect(x, mid - r, 8, 2 * r, accent if selected else pale, 2, "mark")
            if selected:
                rect(802, mid - 23, 389, 46, "transparent")
                txt(810, mid + 6, name.split(".")[-1], 18, ink, 600, "mono root")
            svg.append("</a>")
        svg.append(f'<path d="M1205 {mid}h32m-7 -6 7 6 -7 6" fill="none" '
                   f'stroke="{accent}" stroke-width="2.5" stroke-linecap="round"/>')
        txt(1262, mid - 4 if supporting else mid + 6, dep.split(".")[-1], 18, accent, 600, "mono")
        if supporting:
            txt(1262, mid + 20, tr("Theorem", "定理") if kind == "theorem" else tr("Constant", "常量"),
                16, muted)
        svg.append("</g>")

    rect(0, 0, width, height, "#fff")
    rect(0, 0, width, 192, navy)
    rect(0, 0, 10, 192, "#69d5bf")
    txt(52, 43, f"PEPS / LEAN 4    ·    v{VERSION}    ·    {MAP_DATE}", 19, "#86ddcc", 700)
    txt(50, 109, title, 45, "#fff", 700)
    txt(53, 155, guide, 18, "#d3e6ed")
    stats = [(1028, f"{n_main}/{n_main}", tr("Main theorems", "正文定理")),
             (1213, n_entries, tr("Lean entries", "正文入口")),
             (1384, n_support, tr("Supporting results", "辅助结论")),
             (1593, n_cases, tr("Parameter pairs", "参数特化"))]
    for x, value, caption in stats:
        txt(x, 100, value, 42, "#fff", 700)
        txt(x, 139, caption, 18, "#d3e6ed")
    headings(top - 52, False)
    for i, line in enumerate(lines[:n_main]):
        draw_row(i, top + i * row_h, line)

    rect(0, cert_y, width, 252, "#edf6f5")
    txt(52, cert_y + 46, tr("08    Numerical certificates for checkerboard sampling",
                             "08    棋盘格采样用到的数值证书"), 26, navy, 700)
    for x, key, a, b in [
        (53, "D = 6,  p = 2", tr(f"{len(tables)} star families", f"{len(tables)} 组星形证书"),
         tr(f"{integers:,} integer rows", f"{integers:,} 行整数数据")),
        (570, "D = 7,  p = 2", tr("Spin and block comparisons", "自旋与块比较"),
         tr("Polygon series bound  35118 / 10⁶", "多边形级数上界  35118 / 10⁶")),
        (1140, tr("Other dimensions", "其他维数"), "ThroughEight",
         tr("D ≥ 8 at p = 2    ·    D ≥ 6 at p ≥ 3", "p = 2 时 D ≥ 8    ·    p ≥ 3 时 D ≥ 6"))]:
        rect(x, cert_y + 76, 5, 89, teal)
        txt(x + 21, cert_y + 95, key, 21, navy, 700)
        txt(x + 21, cert_y + 130, a, 19)
        txt(x + 21, cert_y + 161, b, 19)
    txt(53, cert_y + 217, tr(
        f"The general theorem covers all D ≥ 6 and p ≥ 2. The audit also verifies {n_cases} individual pairs.",
        f"全称定理覆盖所有 D ≥ 6 且 p ≥ 2 的整数参数。另对 {n_cases} 组具体参数逐项核验。"), 20, navy, 600)

    txt(52, support_y + 57, tr("Supporting proofs", "辅助证明"), 33, indigo, 700)
    txt(53, support_y + 96, tr(
        "These results have their own reference paths. A first step can be a theorem or a constant in the statement or proof.",
        "辅助结论单独审计，不计入正文定理数。每行举出一条引用路径的首步，可能是陈述或证明中用到的定理或常量。"), 19)
    txt(width - 54, support_y + 56, tr(f"{len(data['support'])} files    /    {n_support} results",
                                      f"{len(data['support'])} 个文件    /    {n_support} 条结论"),
        22, indigo, 700, anchor="end")
    headings(sub_top - 52, True)
    for i, line in enumerate(lines[n_main:]):
        draw_row(i, sub_top + i * extra_h, line, True)

    rect(0, foot, width, 154, navy)
    txt(52, foot + 47, tr(
        f"The {n_entries} main entries contain {n_direct:,} direct project references. The arrows show one example per row.",
        f"{n_entries} 个正文入口共记录 {n_direct:,} 条项目内直接引用。箭头从使用者指向被引用的声明，每行选取一个示例。"),
        21, "#fff", 700)
    txt(53, foot + 86, tr(
        "Theorem 01 assumes actual-prefix locality. Theorem 03 establishes its local estimates under the Gaussian law.",
        "第 01 条保留实际前缀局部性假设。第 03 条在原始高斯分布下证明所需的局部估计。"), 18, "#d3e6ed")
    txt(53, foot + 121, tr(
        "Short names omit namespaces. Keep DEPENDENCIES.html beside this SVG to open full names, statements and paths.",
        "图中短名省略命名空间。将 DEPENDENCIES.html 与本图保存在同一目录，即可查看全名、陈述和路径。"), 18, "#d3e6ed")
    return "\n".join([*svg, "</svg>"]) + "\n"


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
