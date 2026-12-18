import PEPSProofs.CheckerboardSevenOpenKernel

/-! A supporting line for the extended inverse energy, including singular distributions. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

theorem inverse_support {m x r : ℝ} (hr : 1 ≤ r) (hm : 0 < m) (hx : 0 ≤ x) :
    ENNReal.ofReal (m ^ (-r) * (1 + r * (1 - x / m))) ≤ readoutInverseEnergy r x := by
  have hp := zero_lt_one.trans_le hr
  rcases hx.eq_or_lt with h | h
  · simp [← h, readoutInverseEnergy, ENNReal.top_rpow_of_pos hp]
  rw [readoutInverseEnergy_of_pos hp.le h]
  apply ENNReal.ofReal_le_ofReal
  have ha : 1 - x / m ≤ m / x - 1 := by
    field_simp
    nlinarith [sq_nonneg (m - x)]
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ m / x - 1 by linarith [div_pos hm h]) hr
  rw [add_sub_cancel] at hb
  have hc := (add_le_add_right (mul_le_mul_of_nonneg_left ha hp.le) 1).trans hb
  refine (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hm.le _)).trans_eq ?_
  rw [Real.div_rpow hm.le h.le, Real.rpow_neg hm.le, Real.rpow_neg h.le]
  have ht := (Real.rpow_pos_of_pos hm r).ne'
  field_simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem ofReal_mean_bound {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hi : Integrable (fun x ↦ max (f x) 0) μ := hf.pos_part
  have hn : 0 ≤ᵐ[μ] (fun x ↦ max (f x) 0) := Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hi fun _ ↦ le_max_left _ _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  exact lintegral_congr fun x ↦ by simp

theorem inverse_mean [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 1 ≤ r) :
    readoutInverseEnergy r (∫ x, f x ∂μ) ≤ ∫⁻ x, readoutInverseEnergy r (f x) ∂μ := by
  rcases (integral_nonneg (f := f) hn (μ := μ)).eq_or_lt with hm | hm
  · have hz := (integral_eq_zero_iff_of_nonneg (f := f) hn hf).mp hm.symm
    rw [← hm, lintegral_congr_ae (f := fun x ↦ readoutInverseEnergy r (f x))
      (g := fun _ ↦ readoutInverseEnergy r 0) (hz.mono fun x hx ↦ congrArg _ hx)]
    simp
  let m := ∫ x, f x ∂μ
  have hi := hf.div_const m
  have hj : Integrable (fun x ↦ 1 - f x / m) μ := (integrable_const (μ := μ) (1 : ℝ)).sub hi
  have hk : Integrable (fun x ↦ 1 + r * (1 - f x / m)) μ := (integrable_const (μ := μ) (1 : ℝ)).add (hj.const_mul r)
  have ht := ofReal_mean_bound (hk.const_mul (m ^ (-r)))
  refine le_trans ?_ (ht.trans (lintegral_mono fun x ↦ inverse_support hr hm (hn x)))
  rw [readoutInverseEnergy_of_pos (zero_le_one.trans hr) hm, integral_const_mul,
    integral_add (integrable_const _) (hj.const_mul r), integral_const_mul,
    integral_sub (integrable_const _) hi, integral_div]
  simp [m,hm.ne']

end PEPSProofs.ReadoutBorn.SevenBoundary
