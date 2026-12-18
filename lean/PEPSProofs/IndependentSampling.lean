module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PEPSProofs.Sign

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The variance of independent complex samples

The variance of independent complex samples yields the mean-square error of the
finite importance estimator in `prop:sampling`.
-/

@[expose] public section

namespace PEPSProofs

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private noncomputable def complexVariance (X : Ω → ℂ) : ℝ :=
  variance (fun ω => RCLike.re (X ω)) μ + variance (fun ω => RCLike.im (X ω)) μ

private theorem complex_sq_norm_split (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two]

private theorem integral_complex_sq_norm {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    (∫ ω, ‖X ω‖ ^ 2 ∂μ) = (∫ ω, (X ω).re ^ 2 ∂μ) + (∫ ω, (X ω).im ^ 2 ∂μ) := by
  simp only [complex_sq_norm_split]
  exact integral_add hX.re.integrable_sq hX.im.integrable_sq

private theorem variance_smul_independent_sum {M : ℕ} (c : ℝ) (X : Fin M → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (h_indep : iIndepFun X μ) :
    variance (c • ∑ i, X i) μ = c ^ 2 * ∑ i, variance (X i) μ := by
  rw [variance_smul, IndepFun.variance_sum (fun i _ => hX i)
    (fun _ _ _ _ hne => h_indep.indepFun hne)]

variable [IsProbabilityMeasure μ]

private theorem complex_variance_eq_mse {X : Ω → ℂ} (hX : MemLp X 2 μ) {z : ℂ}
    (h_mean : (∫ ω, X ω ∂μ) = z) :
    complexVariance μ X = ∫ ω, ‖X ω - z‖ ^ 2 ∂μ := by
  calc
    _ = (∫ ω, ((X ω).re - z.re) ^ 2 ∂μ) + (∫ ω, ((X ω).im - z.im) ^ 2 ∂μ) := by
      rw [complexVariance, variance_eq_integral hX.re.aemeasurable,
        variance_eq_integral hX.im.aemeasurable, integral_re (hX.integrable one_le_two),
        integral_im (hX.integrable one_le_two), h_mean]
      rfl
    _ = _ := by
      symm
      simpa only [Pi.sub_apply, Complex.sub_re, Complex.sub_im] using
        integral_complex_sq_norm μ (hX.sub (memLp_const z))

private theorem complex_variance_eq_second_moment {X : Ω → ℂ} (hX : MemLp X 2 μ) {z : ℂ}
    (h_mean : (∫ ω, X ω ∂μ) = z) :
    complexVariance μ X = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖z‖ ^ 2 := by
  have h_norm_z : ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := complex_sq_norm_split z
  rw [complexVariance, variance_eq_sub hX.re, variance_eq_sub hX.im,
    integral_re (hX.integrable one_le_two), integral_im (hX.integrable one_le_two), h_mean,
    integral_complex_sq_norm μ hX, h_norm_z]
  change (∫ ω, (X ω).re ^ 2 ∂μ) - z.re ^ 2 + ((∫ ω, (X ω).im ^ 2 ∂μ) - z.im ^ 2) = _
  change _ = (∫ ω, (X ω).re ^ 2 ∂μ) + (∫ ω, (X ω).im ^ 2 ∂μ) - (z.re ^ 2 + z.im ^ 2)
  ring

/-- The mean-square error of the average of `M` independent complex samples.
The samples share an exact mean `z` and second moment `m₂`. -/
theorem independent_complex_mean_mse {M : ℕ} (hM : 0 < M) (X : Fin M → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (h_indep : iIndepFun X μ) (z : ℂ) (m₂ : ℝ)
    (h_mean : ∀ i, (∫ ω, X i ω ∂μ) = z)
    (h_second : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = m₂) :
    (∫ ω, ‖((M : ℝ)⁻¹ • ∑ i, X i ω) - z‖ ^ 2 ∂μ) = (m₂ - ‖z‖ ^ 2) / M := by
  let c : ℝ := (M : ℝ)⁻¹
  let mean : Ω → ℂ := c • ∑ i, X i
  have hMnz : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_mean_mem : MemLp mean 2 μ := (memLp_finsetSum' _ fun i _ => hX i).const_smul c
  have h_mean_int : (∫ ω, mean ω ∂μ) = z := by
    simp only [mean, Pi.smul_apply, Finset.sum_apply]
    rw [integral_smul, integral_finsetSum _ (fun i _ => (hX i).integrable one_le_two)]
    simp only [h_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ M z, smul_smul, inv_mul_cancel₀ hMnz, one_smul]
  have h_re_mean : (fun ω => RCLike.re (mean ω)) = c • ∑ i, (fun ω => RCLike.re (X i ω)) := by
    change (fun ω => (mean ω).re) = c • ∑ i, (fun ω => (X i ω).re)
    ext ω
    simp only [mean, Pi.smul_apply, Finset.sum_apply, Complex.smul_re, smul_eq_mul]
    congr 1
    exact map_sum Complex.reCLM (fun i => X i ω) Finset.univ
  have h_im_mean : (fun ω => RCLike.im (mean ω)) = c • ∑ i, (fun ω => RCLike.im (X i ω)) := by
    change (fun ω => (mean ω).im) = c • ∑ i, (fun ω => (X i ω).im)
    ext ω
    simp only [mean, Pi.smul_apply, Finset.sum_apply, Complex.smul_im, smul_eq_mul]
    congr 1
    exact map_sum Complex.imCLM (fun i => X i ω) Finset.univ
  have h_re_indep := h_indep.comp (fun _ => Complex.re) (fun _ => Complex.continuous_re.measurable)
  have h_im_indep := h_indep.comp (fun _ => Complex.im) (fun _ => Complex.continuous_im.measurable)
  have h_var_mean : complexVariance μ mean = c ^ 2 * ∑ i, complexVariance μ (X i) := by
    conv_lhs => rw [complexVariance, h_re_mean, h_im_mean]
    rw [variance_smul_independent_sum μ c _ (fun i => (hX i).re) h_re_indep,
      variance_smul_independent_sum μ c _ (fun i => (hX i).im) h_im_indep,
      ← mul_add, ← Finset.sum_add_distrib]
    rfl
  calc
    _ = ∫ ω, ‖mean ω - z‖ ^ 2 ∂μ := by simp only [mean, c, Pi.smul_apply, Finset.sum_apply]
    _ = complexVariance μ mean := (complex_variance_eq_mse μ h_mean_mem h_mean_int).symm
    _ = c ^ 2 * ∑ i, complexVariance μ (X i) := h_var_mean
    _ = _ := by
      simp only [fun i => complex_variance_eq_second_moment μ (hX i) (h_mean i),
        h_second, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
      field_simp

/-- The normalized absolute weights define a proposal whenever their total is positive. -/
theorem importance_ideal_pmf_exists {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (hA : 0 < absoluteSum w) : ∃ q : PMF ι, ∀ i, (q i).toReal = ‖w i‖ / absoluteSum w := by
  have h_mass : ∑ i, ENNReal.ofReal (‖w i‖ / absoluteSum w) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (norm_nonneg (w i)) hA.le),
      ← Finset.sum_div]
    change ENNReal.ofReal (absoluteSum w / absoluteSum w) = 1
    rw [div_self hA.ne', ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype _ h_mass, fun i => ?_⟩
  exact ENNReal.toReal_ofReal (div_nonneg (norm_nonneg (w i)) hA.le)

section FiniteProposal

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The term weight `w i / q i`, written using real scalar multiplication. -/
noncomputable def importanceSample (w : ι → ℂ) (q : PMF ι) (i : ι) : ℂ :=
  ((q i).toReal)⁻¹ • w i

theorem importance_sample_mean (w : ι → ℂ) (q : PMF ι)
    (h_support : ∀ i, w i ≠ 0 → 0 < (q i).toReal) :
    (∫ i, importanceSample w q i ∂q.toMeasure) = ∑ i, w i := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : w i = 0
  · simp [importanceSample, hw]
  · rw [importanceSample, smul_smul, mul_inv_cancel₀ (h_support i hw).ne', one_smul]

theorem importance_sample_second_moment (w : ι → ℂ) (q : PMF ι)
    (h_support : ∀ i, w i ≠ 0 → 0 < (q i).toReal) :
    (∫ i, ‖importanceSample w q i‖ ^ 2 ∂q.toMeasure) = ∑ i, ‖w i‖ ^ 2 / (q i).toReal := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : w i = 0
  · simp [importanceSample, hw]
  · have hq := h_support i hw
    simp only [importanceSample, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le),
      smul_eq_mul]
    field_simp

omit [Fintype ι] in
private theorem integral_pmf_coordinate {M : ℕ} (q : PMF ι) (i : Fin M)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (f : ι → G) :
    (∫ ω : Fin M → ι, f (ω i) ∂Measure.pi (fun _ : Fin M => q.toMeasure)) =
      ∫ a, f a ∂q.toMeasure := by
  have h_eval := measurePreserving_eval (fun _ : Fin M => q.toMeasure) i
  conv_rhs => rw [← h_eval.map_eq]
  exact (integral_map h_eval.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm

/-- Exact MSE of the i.i.d. estimator for any full-support-on-nonzero-terms proposal. -/
theorem importance_pmf_mean_mse {M : ℕ} (hM : 0 < M) (w : ι → ℂ) (q : PMF ι)
    (h_support : ∀ i, w i ≠ 0 → 0 < (q i).toReal) :
    (∫ ω : Fin M → ι, ‖((M : ℝ)⁻¹ • ∑ i, importanceSample w q (ω i)) - ∑ a, w a‖ ^ 2
      ∂Measure.pi (fun _ : Fin M => q.toMeasure)) =
      ((∑ a, ‖w a‖ ^ 2 / (q a).toReal) - ‖∑ a, w a‖ ^ 2) / M := by
  apply independent_complex_mean_mse (Measure.pi (fun _ : Fin M => q.toMeasure)) hM
  · exact fun i => (MemLp.of_discrete (f := importanceSample w q)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin M => q.toMeasure) i)
  · exact iIndepFun_pi (fun _ => Measurable.of_discrete.aemeasurable)
  · intro i
    rw [integral_pmf_coordinate q i (importanceSample w q), importance_sample_mean w q h_support]
  · intro i
    rw [integral_pmf_coordinate q i (fun a => ‖importanceSample w q a‖ ^ 2),
      importance_sample_second_moment w q h_support]

/-- `prop:sampling` for independent samples from a fixed proposal on a finite configuration set.
The total weight `z` is positive and real. The ideal proposal attains the lower bound. -/
theorem importance_pmf_relative_variance {M : ℕ} (hM : 0 < M) (w : ι → ℂ) (q : PMF ι)
    (h_support : ∀ i, w i ≠ 0 → 0 < (q i).toReal) (z : ℝ) (hz : 0 < z)
    (h_total : (∑ i, w i) = (z : ℂ)) :
    let floor := ((z / absoluteSum w)⁻¹ ^ 2 - 1) / M
    let relativeMSE := (∫ ω : Fin M → ι,
      ‖((M : ℝ)⁻¹ • ∑ i, importanceSample w q (ω i)) - ∑ a, w a‖ ^ 2
        ∂Measure.pi (fun _ : Fin M => q.toMeasure)) / z ^ 2
    floor ≤ relativeMSE ∧
      ((∀ i, (q i).toReal = ‖w i‖ / absoluteSum w) → relativeMSE = floor) := by
  dsimp only
  rw [importance_pmf_mean_mse hM w q h_support, h_total,
    Complex.norm_real, Real.norm_of_nonneg hz.le, div_right_comm]
  change _ ≤ (importanceSecondMoment w (fun i => (q i).toReal) - z ^ 2) / z ^ 2 / M ∧ _
  have h_mass : (∑ i, (q i).toReal) = 1 := by
    have h_pmf_mass : ∑ i, q i = 1 := by simpa only [tsum_fintype] using q.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => q.apply_ne_top i), h_pmf_mass, ENNReal.toReal_one]
  refine ⟨importance_relative_variance w (fun i => (q i).toReal)
    (fun _ => ENNReal.toReal_nonneg) h_support h_mass z hz M, ?_⟩
  intro h_ideal
  change (importanceSecondMoment w (fun i => (q i).toReal) - z ^ 2) / z ^ 2 / M =
    ((z / absoluteSum w)⁻¹ ^ 2 - 1) / M
  have h_pos : 0 < absoluteSum w := calc
    0 < z := hz
    _ = ‖∑ i, w i‖ := by rw [h_total, Complex.norm_real, Real.norm_of_nonneg hz.le]
    _ ≤ absoluteSum w := norm_sum_le _ _
  rw [show (fun i => (q i).toReal) = (fun i => ‖w i‖ / absoluteSum w) from funext h_ideal,
    importance_second_moment_ideal w h_pos, inv_div]
  congr 1
  field_simp

end FiniteProposal

end PEPSProofs
