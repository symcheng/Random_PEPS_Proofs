"""Cross-check the D=7 row inputs and integer scaling against the paper.

The default sample includes only two child permutations per parent. Use
--full on the compute host for the paper's complete 148 x 37,577 kernel.
--emit-lean additionally writes the candidate triangle and independent Lean
batches. Only the successful Lean build and axiom audit certify SpinChecks.
"""

from argparse import ArgumentParser
from ast import literal_eval
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
SRC = HERE / "PEPSProofs"
BOND = runpy.run_path(str(HERE / "check_seven_bond_kernel.py"))
DATA = BOND["SOURCE"].with_name("checkerboard_seven_data.py")
S = 10**7


def orbit_data():
    words = (SRC / "ReadoutWickEightSixData.lean").read_text().split("#[", 1)[1].split("]\n", 1)[0]
    data = literal_eval("[" + words + "]")
    reps = [tuple(w) for w, _, _ in data]
    sizes = [n for _, _, n in data]
    if len(reps) != 148 or reps != sorted(set(reps)) or min(sizes) <= 0 or sum(sizes) != 37577:
        raise ValueError("Unexpected representative order or orbit sizes")
    return reps, sizes


def direct(sizes, a, b):
    return (sizes[b], a) <= (sizes[a], b)


def reverse(sizes, a, b, moments):
    # M(a,b) sums over the child orbit b. Multiply before dividing.
    result = []
    for m in moments:
        q, r = divmod(sizes[a] * m, sizes[b])
        if r:
            raise ValueError(f"Nonintegral reverse at {(a, b)}")
        result.append(q)
    return tuple(result)


def sample_triangle(reps, sizes):
    pairs = [(a, b) for a in range(148) for b in range(148) if direct(sizes, a, b)]
    if len(pairs) != 11026 or sum(sizes[b] for _, b in pairs) != 1975004:
        raise ValueError("Incorrect triangle size")
    if any(direct(sizes, b, a) != (a == b) for a, b in pairs):
        raise ValueError("Repeated directed pair")

    def orbit(x):
        for p in permutations(range(4)):
            for flips in product(range(2), repeat=4):
                g = [2 * p[j] + (k ^ flips[j]) for j in range(4) for k in range(2)]
                yield tuple(g[x[g.index(i)]] for i in range(8))

    def moments(a, b):
        children = set(orbit(reps[b]))
        if len(children) != sizes[b]:
            raise ValueError(f"Wrong orbit size at {b}")
        nums = []
        for y in children:
            k = 7**14 * sum(map(abs, BOND["paper_sectors"](7, reps[a], y)))
            if k.denominator != 1:
                raise ValueError(f"Nonintegral orbit numerator at {(a, b)}")
            nums.append(int(k))
        return sum(nums), sum(n*n for n in nums)

    # Nonintegral size ratios in both orientations, a tie and the singleton.
    for a, b in [(82, 99), (86, 79), (79, 80), (77, 77)]:
        if not direct(sizes, a, b) or reverse(sizes, a, b, moments(a, b)) != moments(b, a):
            raise ValueError(f"Orbit balance failed at {(a, b)}")
    print("11,026 selected orbit pairs, 1,975,004 kernel evaluations. Four orbit pairs tested both ways.")


def inputs():
    row = runpy.run_path(str(DATA))["ROW"]
    data = (SRC / "CheckerboardSevenBondGauges.lean").read_text()
    pairs = literal_eval("[" + data.split("#[", 1)[1].split("]", 1)[0] + "]")
    if len(pairs) != 148 or [list(v) for v in zip(*pairs)] != row["g"] or min(map(min, pairs)) <= 0:
        raise ValueError("Gauge table differs from the paper")
    reps, _ = orbit_data()
    prices = (SRC / "CheckerboardSevenBondPrices.lean").read_text()
    duals = {f"sp{int(c == 'true')}{d}": int(n) for c, d, n in
             re.findall(r"\| (true|false), (\d) => (-?\d+)", prices)}
    if duals != {k: n for k, n in row["dual"].items() if k.startswith("sp")}:
        raise ValueError("Wrong spin dual")
    if "(if i = 1 then 437358 else 0) + 10) / 10000000" not in prices:
        raise ValueError("Unexpected spin charge formula")
    caps = {(int(c == "true"), int(d), int(i)): int(n) for c, d, i, n in
            re.findall(r"\| (true|false), (\d), (\d) => (\d+)", prices)}
    columns = {(c, d, i) for c in range(2) for d in range(1, 5) for i in range(1, min(d, 2) + 1)}
    if set(caps) != columns or row["dual"]["one"] != 437358:
        raise ValueError("Missing spin column or incorrect one-parent charge")
    for (c, d, i), cap in caps.items():
        dual = row["dual"][f"sp{c}{d}"] + (i == 1) * row["dual"]["one"] + 10
        t = Q(dual, 2 * S)
        minorant = sum(t**j / factorial(j) for j in range(8)) - abs(t)**8 / 35840
        if cap != int(S * minorant**8):
            raise ValueError(f"Unexpected cap for {(c, d, i)}")
    return reps, row["g"], caps


def sample(reps):
    for a, x in enumerate(reps):
        terms = []
        for b in (a, (a + 17) % len(reps)):
            y = reps[b]
            raw = BOND["sectors"](7, x, y)
            if raw != BOND["paper_sectors"](7, x, y):
                raise ValueError(f"Sector mismatch at {(a, b)}")
            k = 7**14 * sum(map(abs, raw))
            if k.denominator != 1:
                raise ValueError(f"Nonintegral numerator at {(a, b)}")
            terms.append((b, (int(k), int(k)**2)))
        yield a, terms


def full_rows(lengths):
    sizes, kernels = BOND["paper"]["kernel"](7)
    if sizes != lengths or len(kernels) != 2 or any(len(k) != 148 for k in kernels):
        raise ValueError("Unexpected orbit lengths or matrix dimensions")
    for a in range(148):
        if any(len(k[a]) != 148 for k in kernels):
            raise ValueError("Incomplete row")
        yield a, list(enumerate(zip(kernels[0][a], kernels[1][a])))


def check_balance(table, sizes):
    for a, row in enumerate(table):
        for b, pair in enumerate(row):
            if direct(sizes, a, b) and reverse(sizes, a, b, pair) != table[b][a]:
                raise ValueError(f"Inconsistent moments at {(a, b)}")


def emit_lean(table, sizes, directory):
    """Create one Lake target per parent. No generated theorem assumes a numeric inequality."""
    prefix = "PEPSProofs.CheckerboardSevenSpinGenerated"
    namespace = "PEPSProofs.ReadoutBorn.CheckerboardSeven"
    header = "-- Generated by check_seven_bond_rows.py --emit-lean\n"
    directory.mkdir(exist_ok=True)

    def write(name, imports, body):
        path = directory / (name + ".lean")
        source = header + "".join(f"import {m}\n" for m in imports)
        source += f"\nnamespace {namespace}\n\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n\n"
        source += body + f"\nend {namespace}\n"
        if path.exists():
            old = path.read_text()
            if old == source:
                return
            if not old.startswith(header):
                raise ValueError(f"Refusing to replace {path}")
        path.write_text(source)

    arrays = []
    for a, row in enumerate(table):
        cells = [str(pair) if direct(sizes, a, b) else "(0, 0)" for b, pair in enumerate(row)]
        arrays.append(f"def momentRow{a:03} : Array (ℕ × ℕ) := #[\n  " + ",\n  ".join(cells) + "]\n")
    data = "def candidateMoments : MomentData := #[\n  "
    data += ",\n  ".join(f"momentRow{a:03}" for a in range(148)) + "]\n"
    write("Data", ["PEPSProofs.CheckerboardSevenBondSpinBatch"], "\n".join(arrays) + "\n" + data)

    imports = ["PEPSProofs.ReadoutWickEightSixCachedOrbit"]
    for a in range(148):
        name = f"Parent{a:03}"
        write(name, [prefix + ".Data"], f"""theorem spin{name} : parentChecks candidateMoments {a} := by
  constructor
  · intro b
    fin_cases b <;> decide +kernel
  decide +kernel
""")
        imports.append(prefix + "." + name)

    final = """theorem spinParents : ∀ a, parentChecks candidateMoments a := by
  intro a
  fin_cases a
"""
    final += "".join(f"  · exact spinParent{a:03}\n" for a in range(148))
    final += """
theorem certifiedSpinChecks : SpinChecks := by
  exact spinChecks_of_parents (fun b ↦ wickEightSixCachedOrbit_eq b) spinParents

#print axioms certifiedSpinChecks
open Lean in
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← Lean.collectAxioms ``certifiedSpinChecks).filter (fun k ↦ !standard.contains k)
  unless extra.isEmpty do throwError m!"Unexpected axioms {extra}"
  let deps := (← getConstInfo ``certifiedSpinChecks).getUsedConstantsAsSet
  for d in [``spinChecks_of_parents, ``wickEightSixCachedOrbit_eq, ``spinParents] do
    unless deps.contains d do throwError m!"Missing use of {d}"
"""
    write("Checked", ["Lean", *imports], final)
    print("Generated the candidate table and 148 proof batches. Build " + prefix + ".Checked")


def check(full=False, emit=False):
    reps, gauges, caps = inputs()
    _, sizes = orbit_data()
    sample_triangle(reps, sizes)
    lengths = list(map(BOND["length"], reps))
    if full or emit:
        rows = list(full_rows(lengths))
        table = [[pair for _, pair in terms] for _, terms in rows]
        check_balance(table, sizes)
    else:
        rows = sample(reps)
    for a, terms in rows:
        for (c, d, i), cap in caps.items():
            p, parent = 1 + c, gauges[1 - c][a]
            num = sum(p**(7-lengths[b]) * 7**((7-lengths[b]) * (4-d))
                      * gauges[c][b]**(d-i) * m[i-1] for b, m in terms)
            scale = p**7 * 7**(5*(4-d)) * S**(d-i) * 7**(14*i)
            # Compare the cleared inequality with its unscaled physical factors.
            total = sum(Q(1, p**lengths[b] * 7**((lengths[b]-2)*(4-d)))
                        * Q(gauges[c][b], S)**(d-i) * Q(m[i-1], 7**(14*i)) for b, m in terms)
            if Q(num, scale) != total:
                raise ValueError(f"Wrong normalization at {(c, d, i, a)}")
            if S**(i+1) * num > scale * cap * parent**i:
                raise ValueError(f"Spin cap exceeded at {(c, d, i, a)}")
    print("296 gauges, 14 dual caps and integer scaling matched.")
    print("Full Python check of 2,072 rows." if full or emit else
          "Sample only: two child permutations per parent. Full row bounds unverified.")
    if emit:
        emit_lean(table, sizes, SRC / "CheckerboardSevenSpinGenerated")
    if full or emit:
        return table


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--emit-lean", action="store_true", help="run --full and emit Lean verification batches")
    args = parser.parse_args()
    check(args.full, args.emit_lean)
