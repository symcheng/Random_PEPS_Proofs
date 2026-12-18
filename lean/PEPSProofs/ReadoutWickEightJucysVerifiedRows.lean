import PEPSProofs.ReadoutWickEightJucysBase
import PEPSProofs.ReadoutWickEightJucysRowCheck
import PEPSProofs.ReadoutWickEightJucysStageCheck1
import PEPSProofs.ReadoutWickEightJucysStageCheck2
import PEPSProofs.ReadoutWickEightJucysStageCheck3
import PEPSProofs.ReadoutWickEightJucysStageCheck4
import PEPSProofs.ReadoutWickEightJucysStageCheck5
import PEPSProofs.ReadoutWickEightJucysStageCheck6
import PEPSProofs.ReadoutWickEightJucysStageCheck7
import PEPSProofs.ReadoutWickEightSixTorusMoment

/-! Verify all integer row inequalities from the checked seed, the exact
recurrence stages and the final numeral comparisons. -/

open MeasureTheory ManyBody
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def rowTable : ℕ → WickJucysPackedPairTable
  | 1 => wickEightJucysBaseTable
  | 2 => wickEightJucysStageTable1
  | 3 => wickEightJucysStageTable2
  | 4 => wickEightJucysStageTable3
  | 5 => wickEightJucysStageTable4
  | 6 => wickEightJucysStageTable5
  | 7 => wickEightJucysStageTable6
  | _ => wickEightJucysStageTable7

attribute [local irreducible] wickEightJucysBaseTable
  wickEightJucysStageTable1 wickEightJucysStageTable2 wickEightJucysStageTable3
  wickEightJucysStageTable4 wickEightJucysStageTable5 wickEightJucysStageTable6 wickEightJucysStageTable7

private theorem checkStages (n : ℕ) (hn : 0 < n) (hfit : n ≤ 7) (b : Fin 64) :
    wickEightJucysPackedCheckBatch (wickEightJucysPackedTransitionCheck (rowTable n) (rowTable (n + 1)) n)
      b.val = true := by
  interval_cases n
  · exact wickEightJucysStageChecks1 b
  · exact wickEightJucysStageChecks2 b
  · exact wickEightJucysStageChecks3 b
  · exact wickEightJucysStageChecks4 b
  · exact wickEightJucysStageChecks5 b
  · exact wickEightJucysStageChecks6 b
  · exact wickEightJucysStageChecks7 b

/-- Both manuscript row inequalities hold at every gauge representative. -/
theorem wickEightSixPackedRowCheck_true (i : WickEightSixOrbitIndex) : wickEightSixPackedRowCheck i = true :=
  wickEightSixPackedRowCheck_of_jucys rowTable rfl wickEightJucysBaseTable_eq_seed checkStages i

/-- The actual gauge satisfies both real row bounds at every bond dimension at least six. -/
theorem wickEightSixGaugeRows {d : ℝ} (hd : 6 ≤ d) :
    let f := wickEightSixGauge wickEightSixWeight
    (∀ s ∈ wickEightSpinStates, wickEightGaugeRow d f 1 s ≤ (267 / 200 : ℝ) * f s) ∧
      (∀ s ∈ wickEightSpinStates, wickEightGaugeRow d f 2 s ≤ (521 / 500 : ℝ) * f s ^ 2) :=
  wickEightSixGaugeRows_of_checks hd wickEightSixPackedRowCheck_true

/-- Fourth-moment bound for the native torus readout activity at every
bond dimension at least six. -/
theorem torus_lintegral_deletionSharpActivity_fourth_le_six {L D : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hD : 6 ≤ D)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : TorusVertex L L → Option (Fin 2))
    (B S : Finset (TorusVertex L L)) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (a : Fin 2) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    let f := wickEightSixGauge wickEightSixWeight
    ∃ (k lost : ℕ), k ≤ S.card - 1 ∧
      (2 * k + 4) * L ≤ supportBoundaryCount Q S * L + 4 * S.card ∧
      (2 * lost) * L ≤ 4 * S.card ∧
      (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw Q D 2) ≤
        ENNReal.ofReal (1024 * (((1 + (1 - 2 * q)) ^ (8 : ℕ)) / 4) ^ (S.card - 1) *
          (∑ τ ∈ wickEightSpinStates, wickEightGaugeSite f τ) *
          (267 / 200 : ℝ) ^ k * (521 / 500 : ℝ) ^ (S.card - 1 - k) *
          (D : ℝ)⁻¹ ^ (2 * supportBoundaryCount Q S) * (10000000 / 68980 : ℝ) ^ (2 * lost)) :=
  torus_lintegral_deletionSharpActivity_fourth_le_sixRows hD wickEightSixPackedRowCheck_true hq hq₁ h B S r hr hS a

end PEPSProofs.ReadoutBorn
