import PEPSProofs.GaussianDeletion
import Mathlib.MeasureTheory.Integral.Prod

/-! The third inverse denominator in the signed checkerboard comparison
cancels in its positive Laplace integral. The other two denominators
remain on the same original sample. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private abbrev positiveRayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- Lebesgue measure on the positive values of all three Laplace
parameters. -/
def checkerboardLaplaceTripleMeasure : Measure (ℝ × ℝ × ℝ) :=
  positiveRayMeasure.prod (positiveRayMeasure.prod positiveRayMeasure)

instance : SFinite checkerboardLaplaceTripleMeasure :=
  inferInstanceAs (SFinite (positiveRayMeasure.prod (positiveRayMeasure.prod positiveRayMeasure)))

private theorem checkerboard_lintegral_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r * t)))) = ENNReal.ofReal r⁻¹ := by
  have hE : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi 0) := by
    simpa only [Real.rpow_zero, Real.rpow_one, one_mul, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (by norm_num) zero_lt_one hr
  rw [← ofReal_integral_eq_lintegral_ofReal hE
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  congr 1
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one, one_div]
    using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one hr

/-- The positive three-denominator Laplace integral, with numerator
`z'`, is the original mixed inverse of `z` and `z₀`. -/
theorem checkerboard_three_laplace_mass {z z₀ z' : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) (hz' : 0 < z') :
    (∫⁻ q, ENNReal.ofReal (z' * Real.exp (-(q.1 * z + q.2.1 * z₀ + q.2.2 * z')))
      ∂checkerboardLaplaceTripleMeasure) = ENNReal.ofReal ((z * z₀)⁻¹) := by
  let f (q : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (z' * Real.exp (-(q.1 * z + q.2.1 * z₀ + q.2.2 * z')))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  let e (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(r * t)))
  have he (r : ℝ) : Measurable (e r) := by dsimp only [e]; fun_prop
  have hSplit (a b c : ℝ) :
      f (a, b, c) = ((e z a * e z₀ b) * ENNReal.ofReal z') * e z' c := by
    dsimp only [f, e]
    rw [show -(a * z + b * z₀ + c * z') = -(z * a) + (-(z₀ * b) + -(z' * c)) by ring]
    simp only [Real.exp_add, ENNReal.ofReal_mul hz'.le, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  have hCancel : ENNReal.ofReal z' * ENNReal.ofReal z'⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hz'.le, mul_inv_cancel₀ hz'.ne', ENNReal.ofReal_one]
  change (∫⁻ q, f q ∂positiveRayMeasure.prod (positiveRayMeasure.prod positiveRayMeasure)) = _
  rw [lintegral_prod _ hf.aemeasurable]
  have hFib (a : ℝ) : Measurable (fun q : ℝ × ℝ ↦ f (a, q)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [lintegral_prod _ (hFib _).aemeasurable, hSplit, lintegral_const_mul _ (he z')]
  have hE' : (∫⁻ c, e z' c ∂positiveRayMeasure) = ENNReal.ofReal z'⁻¹ :=
    checkerboard_lintegral_exp_neg_mul hz'
  simp_rw [hE', mul_assoc, hCancel, mul_one, lintegral_const_mul _ (he z₀)]
  have hE₀ : (∫⁻ b, e z₀ b ∂positiveRayMeasure) = ENNReal.ofReal z₀⁻¹ :=
    checkerboard_lintegral_exp_neg_mul hz₀
  have hE : (∫⁻ a, e z a ∂positiveRayMeasure) = ENNReal.ofReal z⁻¹ :=
    checkerboard_lintegral_exp_neg_mul hz
  rw [hE₀, lintegral_mul_const _ (he z), hE, ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
  congr 1
  field_simp [hz.ne', hz₀.ne']

/-- The positive mass identity under the original law of the three
readouts, without any independence assumption between them. -/
theorem checkerboard_mixed_laplace_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {z z₀ z' : Ω → ℝ}
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω) :
    (∫⁻ v, ENNReal.ofReal (z' v.2 *
        Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2)))
      ∂checkerboardLaplaceTripleMeasure.prod μ) =
      ∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ := by
  let f (v : (ℝ × ℝ × ℝ) × Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (z' v.2 *
      Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2)))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  change (∫⁻ v, f v ∂checkerboardLaplaceTripleMeasure.prod μ) = _
  rw [lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hPos] with ω hω
  exact checkerboard_three_laplace_mass hω.1 hω.2.1 hω.2.2

end PEPSProofs.ReadoutBorn
