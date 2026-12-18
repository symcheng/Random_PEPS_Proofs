"""Compare D=7 local indices and coefficients with the manuscript checker.

This checks all admissible words, their reflection classes, the integer
strip matrices and drift prices. It does not prove the logarithmic window
inequalities, inverse integrals or spin bounds.
"""

from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
SRC = HERE / "PEPSProofs"
PAPER = HERE.parent / "notes" / "theory_2026-12-03"


def body(module, name):
    text = (SRC / (module + ".lean")).read_text()
    return text.split("def " + name + " ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0].strip()


def table(module, name):
    return literal_eval(body(module, name).replace("![", "["))


def require(ok, context):
    if not ok:
        raise ValueError(context)


def operations(checker, dual):
    expr = body("CheckerboardSevenBondCharge", "operationCharge")
    require(" ".join(expr.split()) == (
        "(972623 * (b.blackCount : ℚ) + 603742 * b.whiteCount - "
        "272162 * h - 112545 * b.earlierEdges + 10) / 10000000"), "operation signs")
    prices = list(map(int, re.findall(r"\d+", expr)))
    require(prices == [dual["core0"], dual["core1"], -dual["gifts"],
                       dual["edgefloor"], 10, 10**7], "operation prices")
    require(dual["core1"] + dual["gifts"] == 331580, "white charge")
    rows = set()
    for parts, h, features in checker["operation_features"]():
        black = int(parts[0][0] == 0)
        white = len(parts) - black
        edges = sum(i for _, i in parts) + len(parts) - 1
        value = sum(dual.get(k, 0) * v for k, v in features.items())
        require(value == prices[0] * black + prices[1] * white - prices[2] * h - prices[3] * edges,
                (parts, h))
        rows.add((parts, h))
    require(len(rows) == 27, "operation count")


def strip_data(row, checker):
    """Compare the embedded entries in the same order as the checker."""
    module = "CheckerboardSevenBondMatrices"
    heights = table(module, "stripHeight")
    matrices = body(module, "stripMatrices")
    blocks = literal_eval(re.sub(r"--[^\n]*", "", matrices).replace("![", "[").replace("#[", "["))
    require(len(blocks) == len(heights) == 12, "strip law count")
    entries = rows = off_scale = 0
    for i, (h, block) in enumerate(zip(heights, blocks), 2):
        kind, height, _, kernels = row["laws"][f"law{i}"]
        n = 2 ** h
        require(kind == "strip" and h == height and h in (2, 3)
                and len(block) == n * n and len(kernels) == 2, ("law", i))
        for a, state in enumerate(product(range(2), repeat=h)):
            # finFunctionFinEquiv after reversing the column reads the top bit first.
            code = sum(bit << j for j, bit in enumerate(reversed(state)))
            require(code == a and checker["compatible"](state) == (code,), ("state", h, a))
            for c, matrix in enumerate(kernels):
                actual = [block[n * code + b][c] for b in range(n)]
                require(len(matrix) == n and actual == list(matrix[a]) and min(actual) > 0,
                        ("strip row", i, c, a))
                entries += n
                rows += 1
                off_scale += sum(actual) != 10**7
    require((entries, rows, off_scale) == (864, 136, 72), "strip sizes or row totals")
    require(body(module, "columnNumber") == "finFunctionFinEquiv (fun i ↦ x i.rev)"
            and body(module, "matrixIndex") == "finProdFinEquiv (columnNumber x, columnNumber y)"
            and body(module, "letterWeight").endswith("if c then u.2 else u.1")
            and "normalizeStrip (matrix_height i) (letterWeight i)" in body(module, "sevenStrips"),
            "strip lookup convention")

    module = "CheckerboardSevenBondCertificate"
    zero = literal_eval(body(module, "nilFee"))
    require(zero == ((0, 0), (0, 0)), "zero drift entry")
    order = re.findall(r"driftBlock[0-2]{2}", body(module, "driftPrices"))
    require(order == [f"driftBlock{i}{j}" for i, j in product(range(3), repeat=2)],
            "drift prefix order")
    found = {}
    for name in order:
        data = literal_eval(body(module, name).replace("#[", "[").replace("nilFee", repr(zero)))
        require(len(data) == 81, ("drift block", name))
        for suffix, values in zip(product("012", repeat=4), data):
            word = name[-2:] + "".join(suffix)
            for axis, col in product(range(2), repeat=2):
                if values[axis][col]:
                    found[f"drift{axis}{col}-{word}"] = values[axis][col]
    expected = {k: v for k, v in row["dual"].items() if k.startswith("drift") and v}
    require(found == expected and len(found) == 335, "sparse drift prices")
    require(body(module, "driftIndex") == "finProdFinEquiv.symm (readoutEightWordCode v)"
            and body(module, "sevenPotential").endswith(
                "let t := if vertical then u.2 else u.1\n  if c then t.2 else t.1")
            and body(module, "SevenWindowChecks") ==
            "CodeChecks (sevenPotential false) (sevenPotential true) (exactScores sevenStrips)",
            "drift lookup convention")
    print("12 laws, 864 weights, 136 row sums (72 differ from 10^7), 335 nonzero drift prices")


def polygon_data():
    path = PAPER.parent / "theory_2026-12-01" / "seam_polygon_counts.tsv"
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    require([n for n, _ in rows] == list(range(4, 111, 2)), "polygon perimeters")
    module = "CheckerboardSevenBondPrefix"
    table_data = literal_eval(body(module, "middleTable").replace("#[", "["))
    require(table_data == [g for _, g in rows[8:52]], "polygon targets")
    require(body(module, "middleCap") == "51 * middleTable[k]?.getD 0 / 50",
            "polygon rounding")
    z, rate = Q(739, 2000), Q(67347, 25000)
    first = sum(g * z**n for n, g in rows[:8])
    middle = sum((51 * g // 50) * z**n for n, g in rows[8:52])
    last = sum(2 * 738690 * Q(1684, 1000) * rate**(n - 19) * z**n / n for n in (108, 110))
    require(first <= Q(29421, 10**6) and middle <= Q(925, 10**6) and last <= Q(184, 10**6)
            and first + middle + last <= Q(3053, 10**5), "polygon budget")
    print("Polygon budget checked. Counts at lengths 20 through 106 still need proofs.")


def check():
    checker = runpy.run_path(str(PAPER / "checkerboard_seven_check.py"))
    row = runpy.run_path(str(PAPER / "checkerboard_seven_data.py"))["ROW"]
    dual = row["dual"]
    operations(checker, dual)
    strip_data(row, checker)
    polygon_data()
    weights = body("CheckerboardSevenBondLaws", "lawWeight")
    nums = literal_eval(weights.split("] i /")[0].replace("![", "[") + "]")
    require(nums == [dual[f"law{i}"] for i in range(14)] and sum(nums) == 10**7
            and weights.endswith("] i / 10000000"), "law weights")
    require([row["laws"][f"law{i}"] for i in range(2)] ==
            [("polygon", 800), ("polygon", 900)], "polygon parameters")
    require(row["base"] == 9990 and dual["area"] == -10960 and dual["euler"] == 388857,
            "area or Euler constants")

    mod = "ReadoutDeletionEightShapeWord"
    sym = table(mod, "readoutEightWindowSymmetry")
    sides = set(table(mod, "readoutEightWindowSides"))
    bonds = table(mod, "readoutEightWindowBonds")
    tiles = table("CheckerboardSevenBondTiles", "tile")
    drift = body("CheckerboardSevenBondDrift", "driftAt")
    orient = [int(i) for i in re.findall(r"readoutEightWindowSymmetry (\d)", drift)]
    strip = body("CheckerboardSevenBondWindowCosts", "stripAt")
    require(orient[:2] == [int(i) for i in re.findall(r"readoutEightWindowSymmetry (\d)", strip)]
            and len(orient) == 4 and drift.endswith("/ 20000000"), "strip average")
    reorder = literal_eval(body("CheckerboardSevenBondDrift", "rowTable").split("!")[1][:-1])
    stems = [literal_eval(body("ReadoutDeletionEightShapeScore",
                               "readoutEightWindow" + side + "Strip").split("!")[1].split(" i)")[0])
             for side in ("Left", "Right")]

    # The manuscript merges the two reflected orientations. Expand them
    # before comparing with the bottom-to-top indexing of the Lean word.
    reference = {}
    for _, c, group, f, turn, bound in checker["windows"]():
        for w in group:
            require((w, c) not in reference, ("duplicate", w, c))
            reference[w, c] = (set(group), f, turn, bound)

    seen = set()
    fixed = 0
    for w in product(range(3), repeat=9):
        degree = sum(w[i] == 1 for i in sides)
        if all(d == 2 for d in w) or (w[4] != 2 and not degree):
            continue
        if any({w[i], w[j]} == {1, 2} for i, j in bonds):
            continue
        views = [tuple(w[i] for i in p) for p in sym]
        group = {views[i] for i in orient[:2]}
        fixed += len(group) == 1
        halo = set()
        for a, b, c, d in tiles:
            if (w[a] == w[b] == 1 or w[a] == w[c] == 1 or w[c] == w[d] == w[b] == 1):
                halo.update((a, b, c, d))
        core = int(w[4] == 1 or 4 in halo)
        edges = Q(len(sides & halo), 2)
        turns = 0
        for v in views:
            sq = (v[0], v[1], v[3], v[4])
            turns += (sq.count(1) == 3) - (sq.count(1) == 1)
            turns += 2 * (sq in ((0, 1, 1, 0), (1, 0, 0, 1)))
        for col in (0, 1):
            key = (views[orient[0]], col)
            expected, features, turn, bound = reference[key]
            require(key not in seen and group == expected, ("orbit", key))
            seen.add(key)
            require(turn == Q(turns, 8) and bound == (w[4] == 0) * degree and
                    features["edgefloor"] == edges and features[f"core{col}"] == -core and
                    features["gifts"] == -col * core and
                    features["euler"] == 4 * (w[4] == 0 and degree == 4) - turn, ("geometry", key))
            # Compare the sparse signed coefficients, including zero-price entries.
            delta = Counter()
            for k, i in enumerate(orient):
                axis = k // 2
                for side, stem in enumerate(stems):
                    digits = [views[i][j] for j in stem]
                    code = "".join(str(digits[j]) for j in (reorder if axis else range(6)))
                    if code != "222222":
                        delta[f"drift{axis}{col ^ side}-{code}"] += Q(2 * side - 1, 2)
            expected_delta = Counter({k: -v for k, v in features.items() if k.startswith("drift")})
            require(delta == expected_delta, ("translation", key))
    require(seen == set(reference) and (len(seen), fixed) == (3012, 130), "coverage")
    require(len(checker["windows"]()) == 1636, "orbit count")
    print("27 operations, 14 weights, 3012 colored windows, 130 fixed words, 1636 colored orbits")


if __name__ == "__main__":
    check()
