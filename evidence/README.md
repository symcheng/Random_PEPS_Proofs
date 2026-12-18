# Reading the audit records

The [joint summary](summary.json) covers all 15 main-text labels in v1.1. Start with the [coverage table](coverage.tsv) for one row per manuscript theorem. The [statement review](../lean/MAIN_THEOREMS.md) explains the mathematical correspondence.

| Question | Record |
| --- | --- |
| Which declarations implement a theorem? | [67 main declarations](theorems.tsv) and [60 supporting declarations](refinements/theorems.tsv) |
| Which constants and theorems occur directly in each type or proof? | [Lean output](Report.log) and [1,682 references with owner modules](direct-uses.tsv) |
| Which numerical comparisons are checked? | [Low-dimensional count and grade theorem](CountComparisons.log), [105 checkerboard instances](joint/paper/parameters.tsv), [eight star tables](joint/tables.tsv) |
| Which modules did v1.1 add? | [59 modules](additional-modules.tsv) with 1,304 declarations including 994 theorems |
| What ran? | [Four joint runs](runs.tsv), [prepared inputs](sources.sha256), [69 compiled objects](compiled.sha256), [73 output digests](worker-logs.sha256) |

The 127 entries are distinct named theorems. Reachability counts include other declarations in their types and proofs. The per-label module counts take the union over a label's entries. Different labels often reach the same modules. The [inventory](../lean/release/Inventory.lean) checks each project declaration at its owner, including private declarations. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Recover the complete Lean output

From the project root, give the following command a new destination.

```sh
python3 -B lean/flagship/receipts.py ../PEPSProofs-logs
```

This recovers every file in the worker log directory. The 71 compiler logs, `build.json` and `compiled.sha256` matched byte for byte across four runs on three workers. A, B and C are anonymous identifiers. Worker A ran twice. Execution times overlap. The [input list](sources.sha256) refers to the prepared directory produced by `python3 -B lean/flagship/replay.py prepare ../PEPSProofs-input`.

The complete `AuditAll.log` has SHA-256
`682a604f8ab68cfe94cffdb60bbb117c436c5e26eef39de990adcb49bf246223`.
The [delta](audit-delta.tsv) retains all 127 axiom lists, the 59 additional module rows, the joint totals and both new reference trees. The [base inventory](refinements/inventory.tsv), [main proof paths](joint/Paths.log) and [supporting paths](refinements/Paths.log) supply the unchanged rows and 125 retained trees. The checker restores the original order, verifies the digest and recomputes the summary. Empty compiler logs have the SHA-256 of an empty file.

[Report.lean](../lean/flagship/Report.lean) and [CountComparisons.lean](../lean/flagship/CountComparisons.lean) ran separately against the same checked objects. Their [report](Report.log) and [enumeration audit](CountComparisons.log) accompany the four runs. [Paths.lean](../lean/release/Paths.lean) retains one shortest reference path per reachable project module, including intermediate declarations. The report separately enumerates every project reference at depth one, so it can contain more direct edges than the retained paths.

## Earlier records used by v1.1

The [core summary](core-summary.json), [two core runs](runs.json), `project/`, `joint/` and `refinements/` retain the v1.0 audit. The earlier 14-label mapping and its narrower observable statement belong to that stage. The [v1.1 theorem index](../lean/flagship/theorem_index.tsv) and [entry points](../ENTRY_POINTS.tsv) give the current mapping. The 65 reused main entries have the same printed types and direct project references in both reports.

[Offline verification and fresh builds](../lean/release/README.md) explain the two ways of checking this evidence. Offline checks rely on recorded Lean output. A fresh build executes the proofs again.
