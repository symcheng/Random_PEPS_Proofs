import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The exterior density tilts the common tensor law. The activity is
charged in its second moment and the two ratios in their fourth moments. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readoutExterior_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W T a b : Ω → ℝ≥0∞) (hW : Measurable W) (hT : Measurable T)
    (ha : Measurable a) (hb : Measurable b)
    (A C D : ℝ≥0∞) (m := ∫⁻ x, W x ∂μ)
    (hT₂ : (∫⁻ x, W x * T x ^ (2 : ℕ) ∂μ) ≤ A * m)
    (ha₄ : (∫⁻ x, W x * a x ^ (4 : ℕ) ∂μ) ≤ C * m)
    (hb₄ : (∫⁻ x, W x * b x ^ (4 : ℕ) ∂μ) ≤ D * m) :
    (∫⁻ x, W x * (T x * (a x * b x)) ∂μ) ≤
      (A ^ (1 / 2 : ℝ) * (C ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) * m := by
  let ν := μ.withDensity W
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  have h₂ (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast x 2
  have hĥT : (∫⁻ x, T x ^ (2 : ℕ) ∂ν) ≤ A * m := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hW (hT.pow_const 2)]
    exact hT₂
  have hĥa : (∫⁻ x, a x ^ (4 : ℕ) ∂ν) ≤ C * m := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hW (ha.pow_const 4)]
    exact ha₄
  have hĥb : (∫⁻ x, b x ^ (4 : ℕ) ∂ν) ≤ D * m := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hW (hb.pow_const 4)]
    exact hb₄
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hT.aemeasurable
    (ha.mul hb).aemeasurable
  have h₂' := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (ha.pow_const (2 : ℕ)).aemeasurable (hb.pow_const (2 : ℕ)).aemeasurable
  simp only [Pi.mul_apply, h₂, ← pow_mul, Nat.reduceMul] at h₁ h₂'
  have hSq : (∫⁻ x, (a x * b x) ^ (2 : ℕ) ∂ν) ≤ (C * m) ^ p * (D * m) ^ p := by
    simp only [mul_pow]
    exact h₂'.trans (mul_le_mul' (ENNReal.rpow_le_rpow hĥa hp) (ENNReal.rpow_le_rpow hĥb hp))
  have hmDouble : m ^ p * m ^ p = m := by
    rw [← ENNReal.rpow_add_of_nonneg p p hp hp, show p + p = 1 by norm_num [p], ENNReal.rpow_one]
  have hMass : (A * m) ^ p * ((C * m) ^ p * (D * m) ^ p) ^ p =
      (A ^ p * (C ^ p * D ^ p) ^ p) * m := by
    calc
      _ = (A ^ p * ((C ^ p) ^ p * (D ^ p) ^ p)) * (m ^ p * ((m ^ p) ^ p * (m ^ p) ^ p)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hp]
        ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_mul (x := m) p p,
          ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp hp) (mul_nonneg hp hp),
          show p * p + p * p = p by norm_num [p], hmDouble, ← ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hmain := h₁.trans (mul_le_mul' (ENNReal.rpow_le_rpow hĥT hp) (ENNReal.rpow_le_rpow hSq hp))
  rw [hMass] at hmain
  have hprod : Measurable (fun x ↦ T x * (a x * b x)) := hT.mul (ha.mul hb)
  have hden : (∫⁻ x, W x * (T x * (a x * b x)) ∂μ) = ∫⁻ x, T x * (a x * b x) ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul μ hW hprod).symm
  exact hden.trans_le hmain

end PEPSProofs.ReadoutBorn
