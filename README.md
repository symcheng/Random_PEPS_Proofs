# Random PEPS Proofs

**Lean 4 · v1.0** · [中文](README.zh-CN.md) · [Statement review](lean/MAIN_THEOREMS.md) · [Proof paths](PROOF_PATHS.md) · [Dependency map](DEPENDENCIES.svg)

Lean proofs for Song Cheng’s *Bath-induced locality in random projected entangled pair states* (10 December 2026). The manuscript studies classical simulation, sampling and the sign problem for random PEPS.

The [statement review](lean/MAIN_THEOREMS.md) covers **all 14 theorem labels in the main text**. It compares the manuscript with the formal hypotheses and conclusions. Lean checks the proofs of the formal statements. The count excludes the Supplemental Material.

The [theorem index](lean/theorem_index.tsv) contains only labels and line ranges. The manuscript is separate. Verification works without it.

## Follow a proof

| Result | Label and review | Lean entry point |
| --- | --- | --- |
| Relative approximation of the squared norm for D, p ≥ 2 assuming actual-prefix locality | [`thm:A`](lean/MAIN_THEOREMS.md#1-actual-prefix-locality-implies-efficient-norm-approximation) | [`thmA`](lean/PEPSProofs/TorusNativeTheorem.lean#L130) |
| Full torus at D = 5, p ≥ 2, L ≥ 3, with the local estimates proved for the Gaussian law | [`fd:thm:fivefull`](lean/MAIN_THEOREMS.md#3-full-torus-at-bond-dimension-five) | [`fiveFullTorus`](lean/PEPSProofs/FiveFullTorusTheorem.lean#L86) |
| Joint Born sampling on one checkerboard color for D ≥ 6, p ≥ 2 and even L ≥ 4 | [`ext:thm:checkerboardsixqubits`](lean/MAIN_THEOREMS.md#8-fixed-and-adaptive-checkerboard-sampling) | [`checkerboard_joint_paper`](lean/StarCertificate/ThroughSeven.lean#L35) |

For checkerboard sampling, fix the protocol before drawing the Gaussian tensors. The protocol may adapt to earlier measurement outcomes. The proof covers the full parameter range above. The [105 individual pairs](evidence/joint/paper/parameters.tsv) are additional checks.

The [66 entries](ENTRY_POINTS.tsv) include auxiliary statements and regression checks. The [60 supporting results](SUPPORTING.tsv) have a separate audit.

Open [DEPENDENCIES.html](DEPENDENCIES.html) **locally in a browser** to see source locations, Lean statements and reference paths offline. To trace the D = 5 proof to its local estimates from the repository root, run

```sh
python3 -B lean/release/routes.py fd:thm:fivefull FrontierGaussianLocalBounds
```

## Check the recorded results

From the repository root on Linux or macOS, use Python 3.9 or later. This check needs only the standard library. On Windows, use WSL with LF line endings.

```sh
python3 -B verify.py
```

The check verifies the [source and evidence hashes](SHA256SUMS), compares the two [recorded runs](evidence/runs.json) and recreates the maps and indexes. The [main](evidence/joint/paper/theorems.tsv) and [supporting](evidence/refinements/theorems.tsv) axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The audits also scan the sources for proof placeholders.

In a full copy, `generated/` sits alongside `lean/` and `evidence/`. If present, the same command checks all 2,170 files in `generated/`. Git tracks the source, generators and audit records. The generated files ship in **PEPSProofs-v1.0.zip**.

If you have the ZIP in the repository root, this command extracts and checks it in a temporary directory.

```sh
python3 -B verify.py --archive PEPSProofs-v1.0.zip
```

The [ZIP checksum](PEPSProofs-v1.0.zip.sha256) applies only to the full release asset. GitHub’s automatic source archives contain the Git files. Both offline checks read saved Lean output. The two recorded audits extracted labels from the manuscript. This edition reads those labels from the index. All Lean sources and original audit records are unchanged.

## Rebuild with Lean

For a fresh check, run both commands from the repository root on Linux. The first command creates a new sibling directory and regenerates the numerical certificates. The second checks the supporting proofs against that build.

```sh
python3 -B lean/release/replay.py ../PEPSProofs-fresh --jobs 4 --threads 8
python3 -B lean/release/refinements.py ../PEPSProofs-fresh
```

Use a new destination each time. This is a server-scale computation. Read the [rebuild instructions](lean/release/README.md#2-rebuild-the-entire-proof) for prerequisites and resource use. The [toolchain](lean/lean-toolchain) pins Lean 4.36.0-rc1 and the [Lake manifest](lean/lake-manifest.json) pins mathlib, TNLean and the other dependencies.

## Citation and license

[Citation metadata](CITATION.cff) identifies the software version. The project’s code and certificate generators use [Apache-2.0](LICENSE). The manuscript and external dependencies retain their [respective rights and licenses](lean/THIRD_PARTY.md).
