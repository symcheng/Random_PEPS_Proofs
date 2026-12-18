import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! Original-law consequences of the corrected moments in `amp:thm:finitepowers`. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {P Z : Ω → ℝ} {b q : ℝ}

/-- Weighted Cauchy–Schwarz in the original probability law. The multiplier
`W` will be the square of the corrected normalized contraction. -/
private theorem weighted_square {W F : Ω → ℝ} (hf : Integrable F μ)
    (h01 : ∀ᵐ x ∂μ, 0 ≤ F x ∧ F x ≤ 1)
    (he : Integrable (fun x ↦ W x * F x) μ)
    (hv : Integrable (fun x ↦ W x ^ 2) μ) :
    (∫ x, W x * F x ∂μ) ^ 2 ≤ (∫ x, F x ∂μ) * ∫ x, W x ^ 2 ∂μ := by
  have hp (t : ℝ) : 0 ≤ (∫ x, F x ∂μ) * (t * t) +
      (-2 * ∫ x, W x * F x ∂μ) * t + ∫ x, W x ^ 2 ∂μ := by
    rw [mul_assoc (-2 : ℝ), ← integral_mul_const, ← integral_mul_const,
      ← integral_const_mul, ← integral_add (hf.mul_const _) ((he.mul_const _).const_mul _),
      ← integral_add (show Integrable (fun x ↦ F x * (t * t) + -2 * (W x * F x * t)) μ from
        (hf.mul_const _).add ((he.mul_const _).const_mul _)) hv]
    apply integral_nonneg_of_ae
    filter_upwards [h01] with x hx
    dsimp
    nlinarith [mul_nonneg hx.1 (sq_nonneg (t - W x)),
      mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (W x))]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

/-- These are the estimates required of the replica computation. `b`
bounds the two identity log moments and `q` bounds the switched ratio. -/
structure CorrectedMoments (μ : Measure Ω) (P Z : Ω → ℝ) (b q : ℝ) : Prop where
  purity_integrable : Integrable P μ
  purity_range : ∀ᵐ x ∂μ, 0 ≤ P x ∧ P x ≤ 1
  second_integrable : Integrable (fun x ↦ Z x ^ 2) μ
  fourth_integrable : Integrable (fun x ↦ Z x ^ 4) μ
  second_lower : Real.exp (-b) ≤ ∫ x, Z x ^ 2 ∂μ
  fourth_upper : (∫ x, Z x ^ 4 ∂μ) ≤ Real.exp b
  switched : (∫ x, Z x ^ 2 * P x ∂μ) ≤ q * ∫ x, Z x ^ 2 ∂μ

theorem CorrectedMoments.switch_integrable (m : CorrectedMoments μ P Z b q) :
    Integrable (fun x ↦ Z x ^ 2 * P x) μ := by
  refine m.second_integrable.mono'
    (m.second_integrable.aestronglyMeasurable.mul m.purity_integrable.aestronglyMeasurable) ?_
  filter_upwards [m.purity_range] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hx.1)]
  exact mul_le_of_le_one_right (sq_nonneg _) hx.2

variable [IsProbabilityMeasure μ]

theorem CorrectedMoments.cauchy (m : CorrectedMoments μ P Z b q) :
    ((∫ x, Z x ^ 2 ∂μ) - ∫ x, Z x ^ 2 * P x ∂μ) ^ 2 ≤
      (∫ x, 1 - P x ∂μ) * ∫ x, Z x ^ 4 ∂μ := by
  have hf : Integrable (fun x ↦ 1 - P x) μ := (integrable_const _).sub m.purity_integrable
  have h01 : ∀ᵐ x ∂μ, 0 ≤ 1 - P x ∧ 1 - P x ≤ 1 := by
    filter_upwards [m.purity_range] with x hx
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have he : Integrable (fun x ↦ Z x ^ 2 * (1 - P x)) μ := by
    simp only [mul_sub, mul_one]
    exact m.second_integrable.sub m.switch_integrable
  have hv : Integrable (fun x ↦ (Z x ^ 2) ^ 2) μ := by
    simp only [← pow_mul]
    exact m.fourth_integrable
  have h := weighted_square (W := fun x ↦ Z x ^ 2) hf h01 he hv
  simp only [mul_sub, mul_one, ← pow_mul, integral_sub m.second_integrable m.switch_integrable] at h
  exact h

theorem CorrectedMoments.impurity_lower (m : CorrectedMoments μ P Z b q) (hq : q ≤ 1) :
    (1 - q) ^ 2 * Real.exp (-3 * b) ≤ ∫ x, 1 - P x ∂μ := by
  have h₀ := sub_nonneg.mpr hq
  have hm : (1 - q) * Real.exp (-b) ≤
      (∫ x, Z x ^ 2 ∂μ) - ∫ x, Z x ^ 2 * P x ∂μ := by
    apply (mul_le_mul_of_nonneg_left m.second_lower h₀).trans
    rw [sub_mul, one_mul]
    exact sub_le_sub_left m.switched _
  have hi : 0 ≤ ∫ x, 1 - P x ∂μ :=
    integral_nonneg_of_ae (m.purity_range.mono fun _ h ↦ sub_nonneg.mpr h.2)
  apply le_of_mul_le_mul_right _ (Real.exp_pos b)
  refine le_trans ?_ (m.cauchy.trans (mul_le_mul_of_nonneg_left m.fourth_upper hi))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
  rw [mul_pow, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
  exact le_of_eq (by congr 2; ring)

/-- In particular the prefactor absorbs a bounded finite-size correction. -/
theorem CorrectedMoments.exponential_lower (m : CorrectedMoments μ P Z b q)
    {C : ℝ} {n D h : ℕ} (hb : b ≤ 1 + C * n / (D : ℝ) ^ h) (hq : q ≤ 1 / 2) :
    Real.exp (-3) / 4 * Real.exp (-(3 * C) * n / (D : ℝ) ^ h) ≤
      ∫ x, 1 - P x ∂μ := by
  apply le_trans _ (m.impurity_lower (by linarith))
  calc
    _ = (1 / 2 : ℝ) ^ 2 * Real.exp (-3 * (1 + C * n / (D : ℝ) ^ h)) := by
      rw [show -3 * (1 + C * n / (D : ℝ) ^ h) =
        -3 + -(3 * C) * n / (D : ℝ) ^ h by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (by norm_num)))
      (Real.exp_pos _).le (sq_nonneg _)

theorem CorrectedMoments.purity_upper (m : CorrectedMoments μ P Z b q)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1) : (∫ x, P x ∂μ) ≤ 3 * b + 2 * q := by
  have h := m.impurity_lower hq'
  rw [integral_sub (integrable_const _) m.purity_integrable, integral_const,
    probReal_univ, one_smul] at h
  have h₁ := Real.add_one_le_exp (-3 * b)
  have h₂ := Real.exp_le_one_iff.mpr (show -3 * b ≤ 0 by linarith)
  nlinarith only [h, h₁, mul_le_mul_of_nonneg_left h₂ hq,
    mul_nonneg (sq_nonneg q) (Real.exp_pos (-3 * b)).le]

end PEPSProofs.AmplitudeFinitePowers
