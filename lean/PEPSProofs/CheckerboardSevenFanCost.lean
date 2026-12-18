import PEPSProofs.CheckerboardSevenFanAverage

/-! The entire squared radius pays the cost before the new bond is drawn. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {B J I O : Type*} {D : ℕ} [Fintype B] [Fintype J] [Fintype O] [DecidableEq I]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → O → B × Fin D → ℂ}

omit [Fintype B] in
theorem measurable_delivery (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (b : B) (r : ℝ) :
    Measurable (fun t : X × Sample (Leg D) ↦ readoutInverseEnergy r
      (readBond (atLabel (A t.1) b) (donorDensity t.2))) := by
  simp_rw [readBond_apply]
  have ha (o d) : Measurable (fun t : X × Sample (Leg D) ↦ atLabel (A t.1) b o d) :=
    (hA o (b,d)).comp measurable_fst
  have hd (i j) : Measurable (fun t : X × Sample (Leg D) ↦ donorDensity t.2 i j) :=
    measurable_donor.eval_matrix.comp measurable_snd
  apply (measurable_readoutInverseEnergy r).comp
  apply Complex.continuous_re.measurable.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_fun_sum _ fun o _ ↦ Finset.measurable_fun_sum _ fun d _ ↦
    (ha o d).mul (Finset.measurable_fun_sum _ fun e _ ↦
      (hd d e).mul (continuous_star.measurable.comp (ha o e)))

omit [SFinite μ] in
theorem positive_integral [IsProbabilityMeasure μ] {f : X → ℝ≥0∞}
    (hf : Measurable f) (hp : ∀ x, f x ≠ 0) : (∫⁻ x, f x ∂μ) ≠ 0 := by
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall hp
  exact ne_of_gt ((lintegral_pos_iff_support hf).mpr (by rw [hs, measure_univ]; exact zero_lt_one))

omit [Fintype B] [SFinite μ] in
theorem delivered_ne [IsProbabilityMeasure μ] (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (b : B) {r : ℝ} (hr : 1 ≤ r) : delivered μ A r b ≠ 0 := by
  have hm := measurable_delivery hA b r
  unfold delivered
  apply positive_integral hm.lintegral_prod_right'
  intro x
  apply positive_integral
  · exact hm.comp (measurable_const.prodMk measurable_id)
  intro y
  unfold readoutInverseEnergy
  exact (ENNReal.rpow_pos_of_nonneg
    (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) (zero_le_one.trans hr)).ne'

theorem energy_smul {K R : Type*} [Fintype K] [Fintype R]
    (a : ℝ) (T : O → K → ℂ) (ψ : Input K R) :
    energy T (a • ψ) = a ^ 2 * energy T ψ := by
  have he : vector T (a • ψ) = a • vector T ψ := by
    ext t
    simp only [vector, PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul, Finset.mul_sum,
      mul_assoc]
  rw [energy, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, energy]

theorem rotor_smul (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    (a : ℝ) (ψ : Bundle B J D) {r : ℝ} (hr : 1 ≤ r) :
    rotor μ A r (a • ψ) = readoutInverseEnergy r (a ^ 2) * rotor μ A r ψ := by
  have h₀ := zero_le_one.trans hr
  have hm := measurable_spin_test hA ψ r
  unfold rotor moment
  rw [← lintegral_const_mul _ (hm.lintegral_prod_right' (ν := μ))]
  apply lintegral_congr
  intro U
  rw [← lintegral_const_mul _ (measurable_inverse hA (spin U ψ) r)]
  exact lintegral_congr fun x ↦ by rw [spin_smul, energy_smul, inverse_mul h₀ (sq_nonneg _)]

theorem rotor_cost (hA : ∀ o b, Measurable (fun x ↦ A x o b))
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞} (hk : K ≠ 0)
    (hu : ∀ v : Bundle B J D, ‖v‖ = 1 → rotor μ A r v ≤ K) (ψ : Bundle B J D) :
    rotor μ A r ψ ≤ readoutInverseEnergy r (‖ψ‖ ^ 2) * K := by
  by_cases hz : ‖ψ‖ = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), readoutInverseEnergy, ENNReal.ofReal_zero,
      ENNReal.inv_zero, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hr),
      ENNReal.top_mul hk]
    exact le_top
  let v := ‖ψ‖⁻¹ • ψ
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hz]
  have he : ‖ψ‖ • v = ψ := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  have heq := rotor_smul (μ := μ) hA ‖ψ‖ v hr
  rw [he] at heq
  rw [heq]
  exact mul_le_mul_right (hu v hv) _

end PEPSProofs.ReadoutBorn.SevenBoundary
