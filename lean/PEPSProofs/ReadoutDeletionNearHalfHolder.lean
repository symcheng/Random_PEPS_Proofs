import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The two Hölder factors used in the fourth-moment decomposition. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readout_nearHalf_coreHolder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T a b : Ω → ℝ≥0∞) (hT : Measurable T) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, T x * (a x * b x) ∂μ) ≤
      (∫⁻ x, T x ^ (4 : ℕ) ∂μ) ^ (1 / 4 : ℝ) *
        ((∫⁻ x, a x ^ (8 / 3 : ℝ) ∂μ) ^ (3 / 8 : ℝ) *
          (∫⁻ x, b x ^ (8 / 3 : ℝ) ∂μ) ^ (3 / 8 : ℝ)) := by
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hT' := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hT.aemeasurable (ha.mul hb).aemeasurable
  have hab := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (ha.pow_const (4 / 3 : ℝ)).aemeasurable (hb.pow_const (4 / 3 : ℝ)).aemeasurable
  have hPow4 (t : ℝ≥0∞) : t ^ (4 : ℝ) = t ^ (4 : ℕ) := by
    simp
  have hPow8 (t : ℝ≥0∞) : (t ^ (4 / 3 : ℝ)) ^ (2 : ℝ) = t ^ (8 / 3 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    congr 1
    norm_num
  simp only [Pi.mul_apply, hPow4, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at hT'
  simp only [Pi.mul_apply, hPow8] at hab
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (4 / 3 : ℝ))] at hT'
  refine hT'.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hab (by norm_num : 0 ≤ (3 / 4 : ℝ))) zero_le) |>.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (3 / 4) = 3 / 8 by norm_num]

theorem readout_nearHalf_leafHolder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ≤
      (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hPow (t : ℝ≥0∞) : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
    simp
  simpa only [Pi.mul_apply, hPow] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha.aemeasurable hb.aemeasurable

end PEPSProofs.ReadoutBorn
