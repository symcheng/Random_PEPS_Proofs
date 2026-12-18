import PEPSProofs.CheckerboardSevenBondEight
import PEPSProofs.CheckerboardSevenBondReal
import PEPSProofs.CheckerboardSevenBondStep

/-! The actual fourth moment in the conditional sampling estimate is a finite
signed permutation sum. This identity does not bound that sum by a row table. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped ENNReal
open TNLean.PEPS (TorusVertex torusGraph)

variable {D L : ℕ} [NeZero D] [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "halo" => checkerboardSevenFaceHalo (L := L)
local notation "Sample" => gaussianGraphSamples Γ D 2
local notation "μ" => gaussianGraphLaw Γ D 2

theorem fourth_real (A : SiteRows Γ D 2) (h : TV → Option (Fin 2))
    (B S : Finset TV) (r : TV) (a : Fin 2) :
    (markedActivity A h B S r a ^ 4).re = |(markedActivity A h B S r a).re| ^ 4 := by
  conv_lhs => rw [← markedActivity_real, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

theorem spinMoment_re (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (a : Fin 2) :
    (spinMoment D h B S r a).re =
      ∫ z, |(markedActivity (gaussianGraphRows z) h B S r a).re| ^ 4 ∂μ := by
  rw [← fourth_integral]
  refine (integral_re (fourth_integrable (D := D) h B S r a)).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ fourth_real _ h B S r a)

theorem fourth_eq_spinMoment (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) :
    fourth D h B S r = ENNReal.ofReal (spinMoment D h B S r 0).re := by
  have hi : Integrable (fun z ↦ (markedActivity (gaussianGraphRows z) h B S r 0 ^ 4).re) μ :=
    (fourth_integrable (D := D) h B S r 0).re
  simp_rw [fourth_real] at hi
  rw [spinMoment_re, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  unfold fourth magnitude
  simp_rw [ENNReal.ofReal_pow (abs_nonneg _) 4]

/-- Eliminate the free fourth-moment bound from the support estimate.
The two conditional inverse-moment bounds still refer to the original sample. -/
theorem supportCost_iff (h : TV → Option (Fin 2)) (B S : Finset TV) (r : TV) (K : ℝ≥0∞) :
    supportCost D h B S r K ↔
      ∃ A Z : ℝ≥0∞,
        ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 h
          B (B ∩ exterior S) (8 / 3) A ∧
        ReadoutCutRatioMoment (G := Γ) (D := D) (halo S) 0 (fun _ ↦ none)
          Finset.univ (exterior S) (8 / 3) Z ∧
        holderBound (ENNReal.ofReal (spinMoment D h B S r 0).re) A Z ≤ K := by
  rw [supportCost, ← fourth_eq_spinMoment]
  constructor
  · rintro ⟨M, A, Z, hm, ha, hz, hk⟩
    exact ⟨A, Z, ha, hz, (mul_le_mul'
      (ENNReal.rpow_le_rpow hm (by norm_num : 0 ≤ (1 / 4 : ℝ))) le_rfl).trans hk⟩
  rintro ⟨A, Z, ha, hz, hk⟩
  exact ⟨_, A, Z, le_rfl, ha, hz, hk⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
