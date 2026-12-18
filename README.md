# Random PEPS Proofs

**v1.1 · Lean 4** · [中文](README.zh-CN.md) · [Statement review](lean/MAIN_THEOREMS.md) · [Dependency map](DEPENDENCIES.svg) · [Audit records](evidence/README.md)

Formal proofs for Song Cheng’s *Bath-induced locality in random projected entangled pair states: classical simulability, sampling, and the sign problem*.

**All 15 main-text theorems** in the manuscript identified by the [v1.1 index](lean/flagship/theorem_index.tsv) have Lean proofs. The [review](lean/MAIN_THEOREMS.md) compares the hypotheses, quantifiers and conclusions of each result with its Lean statements. The count excludes the supplement. All checks work without the manuscript.

## What changed

| Result | Scope | Lean entry |
| --- | --- | --- |
| **04** · [Three low-dimensional cases](lean/MAIN_THEOREMS.md#4-three-low-dimensional-cases) | With bond dimension first, $(D,p)=(3,2),(4,2),(2,3)$. Response bounds, squared norm and four local outputs on every square torus of side $L\ge3$. | [`lowCorner`](lean/flagship/FlagshipPaper.lean#L121) |
| **06** · [Four simultaneous outputs](lean/MAIN_THEOREMS.md#6-four-simultaneous-local-outputs) | All $p,D\ge2$ except $(2,2)$. A single measurable success event covers the four estimates for a fixed query. | [`fullObservables`](lean/flagship/FlagshipPaper.lean#L93) |

The [proof guide](lean/flagship/README.md) follows the new arguments to their Gaussian estimates and 665 exact comparisons. The [arithmetic model](lean/MAIN_THEOREMS.md#arithmetic-model-and-exclusions) counts execution of nonuniform arithmetic circuits. It excludes circuit construction, bit complexity and numerical stability.

## Follow a proof

Open [DEPENDENCIES.html](DEPENDENCIES.html) **locally in a browser** to see Lean’s printed types, axiom lists and actual references. The page works offline in English and Chinese. Both [English](DEPENDENCIES.svg) and [Chinese](DEPENDENCIES-zh.svg) SVGs link to the explorer when opened beside it. GitHub readers can follow [15 selected proof paths](PROOF_PATHS.md) directly to source lines.

The [67 main entries](ENTRY_POINTS.tsv) include formal clauses and regression tests. The [60 supporting results](SUPPORTING.tsv) have separate proofs. For example, [Theorem 1](lean/MAIN_THEOREMS.md#1-actual-prefix-locality-implies-efficient-norm-approximation) assumes actual-prefix locality. [Theorem 3](lean/MAIN_THEOREMS.md#3-full-torus-at-bond-dimension-five) proves the required local estimates at $D=5$ under the Gaussian law.

The [joint audit](evidence/summary.json) covers 4,303 modules and 1,019,521 project declarations, including 614,362 theorems. It rejects project axioms and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. All 15 proofs pass without `sorry`. The [105 checkerboard cases](evidence/joint/paper/parameters.tsv) test specializations of the [quantified result](lean/StarCertificate/ThroughSeven.lean#L35).

## Check the evidence offline

From the project root, use Python 3.9 or later with its standard library.

```sh
python3 -B verify.py
```

This checks hashes, reconstructs the audit logs and regenerates the maps. Git contains the sources, generators and evidence. **PEPSProofs-v1.1.zip** adds 2,170 generated files. The same command checks them in an extracted copy. To compare the full ZIP with a checkout, place the ZIP in the checkout root and run

```sh
python3 -B verify.py --archive PEPSProofs-v1.1.zip
```

## Run Lean again

A fresh build requires a Linux server and a new destination. Read the [build guide](lean/release/README.md) for prerequisites, resource use and the option to reuse a verified core. The [toolchain](lean/lean-toolchain) fixes Lean 4.36.0-rc1 and the [Lake lockfile](lean/lake-manifest.json) pins mathlib, TNLean and the other dependencies.

```sh
python3 -B lean/flagship/rebuild.py ../PEPSProofs-fresh --jobs 4 --threads 8
```

[Version history](CHANGELOG.md) · [Citation metadata](CITATION.cff) · [Apache-2.0](LICENSE) · [Third-party notices and manuscript rights](lean/THIRD_PARTY.md)
