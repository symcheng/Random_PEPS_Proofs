import PEPSProofs.ReadoutSeedJensen

/-! A conditional insertion cost can be multiplied by any nonnegative
weight carried by the unexposed tensors. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readout_weighted_lintegral_prod_bound {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
    (μ : Measure R) (ν : Measure X) [SFinite ν] (f : R × X → ℝ≥0∞)
    (hf : Measurable f) (g : R → ℝ≥0∞) (hg : Measurable g) (C : ℝ≥0∞)
    (h : ∀ᵐ r ∂μ, (∫⁻ x, f (r, x) ∂ν) ≤ C) :
    (∫⁻ z, g z.1 * f z ∂μ.prod ν) ≤ C * ∫⁻ r, g r ∂μ := by
  have hm : Measurable (fun z : R × X ↦ g z.1 * f z) := (hg.comp measurable_fst).mul hf
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ r, g r * (∫⁻ x, f (r, x) ∂ν) ∂μ := by
      refine lintegral_congr fun r ↦ ?_
      have hfr : Measurable (fun x : X ↦ f (r, x)) := hf.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul (g r) hfr
    _ ≤ ∫⁻ r, C * g r ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with r hr
      rw [mul_comm C (g r)]
      exact mul_le_mul_of_nonneg_left hr zero_le
    _ = _ := lintegral_const_mul _ hg

theorem seedInverseFourth_mul_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    seedInverseFourth (a * b) = seedInverseFourth a * seedInverseFourth b := by
  rw [seedInverseFourth_eq_of_pos (mul_pos ha hb), seedInverseFourth_eq_of_pos ha,
    seedInverseFourth_eq_of_pos hb, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _),
    _root_.mul_inv_rev, mul_pow, mul_comm]

end PEPSProofs.ReadoutBorn
