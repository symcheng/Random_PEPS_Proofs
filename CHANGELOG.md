# Release history

## v1.1

The [flagship statement review](lean/MAIN_THEOREMS.md) covers all 15 main-text theorem labels. Thirteen statements retain the earlier mathematical wording after normalization.

- Added [`fd:thm:lowcorner`](lean/flagship/FlagshipPaper.lean#L121) for three dimension pairs, with a separate [Lean count](lean/flagship/CountComparisons.lean) of the 665 rational comparisons.
- Extended [`ext:thm:fullobservables`](lean/flagship/FlagshipPaper.lean#L93) to all $p,D\ge2$ except $(2,2)$. The earlier range remains a case of the new proof.
- Added [59 proof modules](evidence/additional-modules.tsv) to the 4,244-module audit that includes the supporting proofs. The [joint audit](evidence/summary.json) checks 67 main entries and 60 supporting results in one environment.
- Linked both SVGs and the bilingual [offline explorer](DEPENDENCIES.html) to the new evidence. The [Lean report](evidence/Report.log) now prints the types and direct project references for both main and supporting entries.
- Added a [single rebuild command](lean/release/README.md), a common verifier for the repository and the full archive, and [reconstruction of the original worker logs](evidence/README.md).

## v1.0

The [original release](https://github.com/symcheng/Random_PEPS_Proofs/releases/tag/v1.0) covered the earlier manuscript’s 14 main-text labels. Its [core summary](evidence/core-summary.json) and [supporting audit](evidence/refinements/summary.json) supply the pinned base for v1.1.
