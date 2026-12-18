import PEPSProofs.ReadoutDeletionEightGammaDistribution

/-! Gamma powers for the dimer angular comparison. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Changing the shape by the power computes both positive and inverse
moments of a unit-rate Gamma variable in a single formula. -/
theorem readoutGamma_rpow_lintegral {a s : ℝ} (ha : 0 < a) (has : 0 < a + s) :
    (∫⁻ x, ENNReal.ofReal (x ^ s) ∂gammaMeasure a 1) =
      ENNReal.ofReal (Real.Gamma (a + s) / Real.Gamma a) := by
  let c := Real.Gamma (a + s) / Real.Gamma a
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos has) (Real.Gamma_pos_of_pos ha)
  have hmA : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
  have hmB : Measurable (gammaPDF (a + s) 1) := (measurable_gammaPDFReal (a + s) 1).ennreal_ofReal
  have hf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ s)) :=
    (measurable_id'.pow_const _).ennreal_ofReal
  have hEq : (fun x ↦ gammaPDF a 1 x * ENNReal.ofReal (x ^ s)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal c * gammaPDF (a + s) 1 x) := by
    have hNE : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hNE] with x hx
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [gammaPDF_of_neg hx', gammaPDF_of_neg hx', zero_mul, mul_zero]
    · have hDensity : 0 ≤ (1 : ℝ) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) := by
        positivity [Real.Gamma_pos_of_pos ha]
      rw [gammaPDF_of_nonneg hx'.le, gammaPDF_of_nonneg hx'.le, ← ENNReal.ofReal_mul hDensity,
        ← ENNReal.ofReal_mul hc.le]
      congr 1
      have hPow : x ^ (a - 1) * x ^ s = x ^ (a + s - 1) := by
        rw [← Real.rpow_add hx']
        congr 1
        ring
      simp only [Real.one_rpow, one_mul]
      rw [mul_right_comm (1 / Real.Gamma a * x ^ (a - 1)), mul_assoc (1 / Real.Gamma a), hPow]
      unfold c
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos has).ne']
  unfold gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul volume hmA hf]
  change (∫⁻ x, gammaPDF a 1 x * ENNReal.ofReal (x ^ s)) = _
  rw [lintegral_congr_ae hEq, lintegral_const_mul _ hmB, lintegral_gammaPDF_eq_one has zero_lt_one, mul_one]

end PEPSProofs.ReadoutBorn
