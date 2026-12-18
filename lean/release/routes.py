"""Inspect actual Lean dependency paths for the main text, without running Lean."""

from __future__ import annotations

import argparse
from pathlib import Path

from common import ROOT, SPIN_DIRS, main_map, require, rows, star, table


def root_names():
    return "".join(n + "\n" for group in main_map().values() for n in group)


def read_paths(raw, modules, ordered):
    """Validate the per-entry BFS trees. Reject dangling paths and mixed roots."""
    trees, totals = {}, {}
    for line in raw.splitlines():
        tag, root, *data = line.split("\t")
        require(root not in totals, f"Unexpected output after {root}")
        if tag == "PEPS_LINK":
            depth, name, via, mod, kind = data
            depth = int(depth)
            tree = trees.setdefault(root, {})
            require(name and name not in tree and mod in modules, f"Unexpected node {name}")
            require(kind in ("constant", "theorem"), f"Invalid declaration kind {kind}")
            if not tree:
                require(name == root and depth == 0 and via == "-" and kind == "theorem",
                        f"Invalid entry point {root}")
            else:
                require(via in tree and depth == tree[via][0] + 1, f"Broken path at {name}")
            tree[name] = (depth, via, mod, kind)
        else:
            require(tag == "PEPS_REACHED" and root in trees, "Unknown path record")
            count, reached, kept = map(int, data)
            tree = trees[root]
            require(count >= kept == len(tree) and reached == len({v[2] for v in tree.values()}),
                    f"Inconsistent reachability totals for {root}")
            totals[root] = (count, reached, kept)
    require(list(trees) == list(totals) == list(ordered), "Missing or repeated proof root")
    return trees, totals


def write_paths(out, raw, modules, direct):
    labels = {n: label for label, group in main_map().items() for n in group}
    trees, totals = read_paths(raw, modules, labels)
    edges = {(row["declaration"], row["uses"], row["kind"]) for row in rows(direct)}
    for root, tree in trees.items():
        for name, (depth, via, _, kind) in tree.items():
            if depth == 1 and name.startswith(("PEPSProofs.", "_private.PEPSProofs.")):
                require((via, name, kind) in edges, f"Path and direct uses disagree at {name}")
    # Verify that each numerical family is reached from the paper theorem,
    # independent of the import graph or any auxiliary arithmetic tests.
    checker = trees["PEPSProofs.ReadoutBorn.checkerboard_joint_paper"]
    hit = {node[2] for node in checker.values()}
    for part in SPIN_DIRS:
        require(any(m.startswith("PEPSProofs." + part + ".") for m in hit), f"Unused {part}")
    require("PEPSProofs.CheckerboardSevenPolygonCertificate" in hit, "Missing D=7 polygon proof")
    for case in star.STARS.values():
        require(any(m.startswith(case.prefix + "Witness") for m in hit),
                "Missing star family " + case.prefix)
    table(out / "reachability.tsv", ("label", "root", "declarations", "modules", "retained"),
          ((labels[k], k, *v) for k, v in totals.items()))
    table(out / "paths.tsv", ("label", "root", "depth", "name", "via", "module", "kind"),
          ((labels[k], k, depth, n, via, mod, kind) for k, tree in trees.items()
           for n, (depth, via, mod, kind) in tree.items()))


def witnesses(records, label, pattern):
    """One shortest path for each matching module and entry point."""
    found = {}
    paths = {}
    for row in records:
        if row["label"] != label:
            continue
        name, via, root = row["name"], row["via"], row["root"]
        trace = paths[root, name] = ([name] if via == "-" else paths[root, via] + [name])
        mod = row["module"]
        if pattern.casefold() in mod.casefold():
            found.setdefault((root, mod), trace)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=main_map().keys())
    parser.add_argument("module", help="part of the module name, case-insensitive")
    parser.add_argument("--evidence", type=Path, default=ROOT / "evidence")
    args = parser.parse_args()
    found = witnesses(rows(args.evidence / "joint/paths.tsv"), args.label, args.module)
    if not found:
        parser.error("no matching project module was reached from this label")
    for (_, mod), path in found.items():
        print(mod)
        print("  " + "\n    -> ".join(path))


if __name__ == "__main__":
    main()
