import PEPSProofs.ReadoutWickEightGaugeMoment
import PEPSProofs.ReadoutWickEightSixRowProof

/-! The integer representative checks suffice for the original Gaussian
moment bound on the square torus for every bond dimension at least six. -/

open MeasureTheory ManyBody
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- All remaining numerical input for the eight-copy moment is the finite
check on each representative. -/
theorem torus_lintegral_deletionSharpActivity_fourth_le_sixRows {L D : ℕ}
    [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hD : 6 ≤ D)
    (hcheck : ∀ i : WickEightSixOrbitIndex, wickEightSixPackedRowCheck i = true)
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
          (D : ℝ)⁻¹ ^ (2 * supportBoundaryCount Q S) * (10000000 / 68980 : ℝ) ^ (2 * lost)) := by
  let f := wickEightSixGauge wickEightSixWeight
  have hd : (6 : ℝ) ≤ D := by exact_mod_cast hD
  have hf (s : WickEightSpin) : 0 < f s := by
    unfold f wickEightSixGauge
    exact div_pos (by exact_mod_cast wickEightSixWeight_pos s) (by norm_num)
  have hboundary (s : WickEightSpin) (hs : s ∈ wickEightSpinStates) :
      (D : ℝ)⁻¹ ^ (wickSpinLength s - 2) ≤ f s :=
    wickEightSixGauge_boundary_of_int hd wickEightSixWeight s (wickEightSixWeight_bounds hs).2.2
  have hlower (s : WickEightSpin) (hs : s ∈ wickEightSpinStates) :
      (10000000 / 68980 : ℝ)⁻¹ ≤ f s := by
    have h := (wickEightSixWeight_bounds hs).1
    have hw : (68980 : ℝ) ≤ wickEightSixWeight s := by exact_mod_cast h
    calc
      (10000000 / 68980 : ℝ)⁻¹ = (68980 / 10000000 : ℝ) := by norm_num
      _ ≤ f s := div_le_div_of_nonneg_right hw (by norm_num)
  obtain ⟨h₁, h₂⟩ := wickEightSixGaugeRows_of_checks hd hcheck
  exact torus_lintegral_deletionSharpActivity_fourth_le_gaugeRows (by omega)
    (by norm_num) (by norm_num) (by norm_num) f hf hboundary hlower h₁ h₂ hq hq₁ h B S r hr hS a

end PEPSProofs.ReadoutBorn
