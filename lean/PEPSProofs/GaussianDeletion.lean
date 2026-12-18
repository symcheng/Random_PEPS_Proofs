import PEPSProofs.GaussianSite
import QICLean.Probability.ComplexGaussian.RatioTail
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Normalized one-site deletion

The same linear map is used for both fixed incoming density matrices in
`fd:sec:fullfrontier`. The inverse-second-moment calculation isolates the
denominator estimate common to the `A` and `B` charges.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace PEPSProofs

section Normalize

variable {B C O : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup O]
  [Module ℂ B] [Module ℂ C] [Module ℂ O]

/-- The unnormalized local output divided by its trace. -/
noncomputable def deletionNormalize (X : B →ₗ[ℂ] C) (tr : C →ₗ[ℂ] ℂ) (T : B) : C :=
  (tr (X T))⁻¹ • X T

/-- The projected difference for two inputs evaluated with the same `X`.
This is the two-numerator identity with `z_T` in the denominator. -/
theorem deletion_projected_difference (X : B →ₗ[ℂ] C) (tr : C →ₗ[ℂ] ℂ)
    (P : C →ₗ[ℂ] O) (T T' : B) (hT : tr (X T) ≠ 0) (hT' : tr (X T') ≠ 0) :
    P (deletionNormalize X tr T - deletionNormalize X tr T') =
      (tr (X T))⁻¹ • (P (X (T - T')) - tr (X (T - T')) • P (deletionNormalize X tr T')) := by
  simp only [deletionNormalize, map_sub, map_smul, smul_sub, smul_smul]
  rw [sub_sub, ← add_smul]
  have hcoef : (tr (X T))⁻¹ + (tr (X T))⁻¹ *
      ((tr (X T) - tr (X T')) * (tr (X T'))⁻¹) = (tr (X T'))⁻¹ := by
    field_simp
    ring
  rw [hcoef]

end Normalize

/-- The positive Laplace representation of the inverse squared denominator. -/
theorem deletion_inverse_second_laplace {z : ℝ} (hz : 0 < z) :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-(z * t))) = (z ^ 2)⁻¹ := by
  have h : Real.Gamma 2 = 1 := by norm_num [Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hLaplace := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hz
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two, h, mul_one, one_div] at hLaplace
  exact hLaplace.trans (inv_pow z 2)

/-- Multiplying the one-dimensional real Gaussian density by a quadratic
exponential gives a Gaussian with variance `(1 + u)⁻¹`, up to its mass. -/
theorem deletion_real_gaussian_tilt (u : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, Real.exp (-(↑u * x ^ 2) / 2) * f x ∂gaussianReal 0 1) =
      (Real.sqrt (1 + (u : ℝ)))⁻¹ * ∫ x, f x ∂gaussianReal 0 (1 + u)⁻¹ := by
  have hv : (1 + u)⁻¹ ≠ 0 := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  congr 1
  funext x
  have hu : 0 < 1 + (u : ℝ) := by positivity
  have hnorm : (√(1 + (u : ℝ)))⁻¹ * (√(2 * Real.pi * (1 + (u : ℝ))⁻¹))⁻¹ =
      (√(2 * Real.pi))⁻¹ := by
    rw [← div_eq_mul_inv (2 * Real.pi), Real.sqrt_div (by positivity), inv_div]
    field_simp
  have hexp : -(x ^ 2) / (2 * (1 + (u : ℝ))⁻¹) = -(x ^ 2) / 2 + -(↑u * x ^ 2) / 2 := by
    field_simp
    ring
  simp only [gaussianPDFReal, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, sub_zero,
    mul_one, smul_eq_mul, hexp, Real.exp_add]
  rw [← mul_assoc ((√(1 + (u : ℝ)))⁻¹), ← mul_assoc ((√(1 + (u : ℝ)))⁻¹), hnorm]
  ring

/-- The normalized density multiplier for one real coordinate. -/
noncomputable def deletionTiltWeight (u : ℝ≥0) (x : ℝ) : ℝ :=
  Real.sqrt (1 + (u : ℝ)) * Real.exp (-(↑u * x ^ 2) / 2)

private theorem deletionTiltWeight_nonneg (u : ℝ≥0) (x : ℝ) :
    0 ≤ deletionTiltWeight u x := by
  unfold deletionTiltWeight
  positivity

private theorem deletionTiltWeight_integrable (u : ℝ≥0) :
    Integrable (deletionTiltWeight u) (gaussianReal 0 1) := by
  change Integrable (fun x => deletionTiltWeight u x) (gaussianReal 0 1)
  have h : -(u : ℝ) / 2 < 1 / 2 := by linarith [u.coe_nonneg]
  have hmul (x : ℝ) : -(u : ℝ) / 2 * x ^ 2 = -(↑u * x ^ 2) / 2 := by ring
  simpa only [deletionTiltWeight, hmul] using
    (QICLean.ComplexGaussian.integrable_exp_mul_sq_gaussianReal h).const_mul (√(1 + (u : ℝ)))

private theorem deletionTiltWeight_set_integral (u : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S, deletionTiltWeight u x ∂gaussianReal 0 1) = (gaussianReal 0 (1 + u)⁻¹).real S := by
  calc
    _ = √(1 + (u : ℝ)) * (∫ x, Real.exp (-(↑u * x ^ 2) / 2) *
        (S.indicator (fun _ => 1 : ℝ → ℝ)) x ∂gaussianReal 0 1) := by
      rw [← integral_const_mul, ← integral_indicator hS]
      congr 1
      funext x
      by_cases hx : x ∈ S <;> simp [deletionTiltWeight, hx]
    _ = _ := by
      rw [deletion_real_gaussian_tilt, ← Pi.one_def, integral_indicator_one hS, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]

/-- On a finite product of independent standard real Gaussians, the normalized
diagonal quadratic tilt preserves independence and changes each variance
from `1` to `(1 + u j)⁻¹`. -/
theorem deletion_real_product_tilt {J : Type*} [Fintype J] (u : J → ℝ≥0) :
    (Measure.pi fun _ : J => gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (∏ j, deletionTiltWeight (u j) (x j))) =
      Measure.pi (fun j => gaussianReal 0 (1 + u j)⁻¹) := by
  classical
  symm
  apply Measure.pi_eq
  intro S hS
  have hpi : MeasurableSet (Set.pi Set.univ S) :=
    MeasurableSet.pi Set.countable_univ (fun j _ => hS j)
  let w (j : J) := deletionTiltWeight (u j)
  have hInt : Integrable (fun x => ∏ j, w j (x j)) (Measure.pi fun _ : J => gaussianReal 0 1) :=
    Integrable.fintype_prod (fun j => deletionTiltWeight_integrable (u j))
  rw [withDensity_apply _ hpi, ← ofReal_integral_eq_lintegral_ofReal hInt.restrict
    (ae_of_all _ fun x => Finset.prod_nonneg fun j _ => deletionTiltWeight_nonneg (u j) (x j)),
    ← integral_indicator hpi]
  have hInd (x : J → ℝ) : (Set.pi Set.univ S).indicator (fun x => ∏ j, w j (x j)) x =
      ∏ j, (S j).indicator (w j) (x j) := by
    by_cases h : ∀ j, x j ∈ S j
    · simp [h, Set.indicator_of_mem]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [Set.indicator_of_notMem (by simpa only [Set.mem_univ_pi]),
        Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]
  simp_rw [hInd]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [integral_indicator (hS j), deletionTiltWeight_set_integral (u j) (hS j),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro j _
    rw [integral_indicator (hS j), deletionTiltWeight_set_integral (u j) (hS j)]
    exact ENNReal.toReal_nonneg

/-- The inverse-second-moment constant of a shape-`k`, rate-`k` Gamma variable. -/
theorem deletion_gamma_inverse_second {k : ℝ} (hk : 2 < k) :
    (∫ x : ℝ, (x ^ 2)⁻¹ ∂gammaMeasure k k) = k ^ 2 / ((k - 1) * (k - 2)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := sub_pos.mpr hk
  have hpdf : Measurable (gammaPDF k k) := (measurable_gammaPDFReal k k).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    hpdf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x : ℝ => (x ^ 2)⁻¹)]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk0 hk0 _), smul_eq_mul]
  have hzero (x : ℝ) (hx : x ∉ Ioi (0 : ℝ)) : gammaPDFReal k k x * (x ^ 2)⁻¹ = 0 := by
    change ¬ 0 < x at hx
    rcases (not_lt.mp hx).lt_or_eq with hneg | h0
    · simp [gammaPDFReal, not_le.mpr hneg]
    · simp [h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ = ∫ x : ℝ in Ioi 0, (k ^ k / Real.Gamma k) *
        (x ^ ((k - 2) - 1) * Real.exp (-(k * x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change gammaPDFReal k k x * (x ^ 2)⁻¹ = _
      have hpow : x ^ (k - 2 - 1) = x ^ (k - 1) / x ^ 2 := calc
        _ = x ^ (k - 1 - (2 : ℝ)) := congrArg (fun q : ℝ => x ^ q) (by ring)
        _ = _ := by rw [Real.rpow_sub (mem_Ioi.mp hx), Real.rpow_two]
      simp only [gammaPDFReal, ite_eq_left (mem_Ioi.mp hx).le, hpow, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hk2 hk0,
        Real.div_rpow zero_le_one hk0.le, Real.one_rpow]
      have hgamma : Real.Gamma k = (k - 1) * (k - 2) * Real.Gamma (k - 2) := calc
        _ = Real.Gamma ((k - 1) + 1) := congrArg _ (by ring)
        _ = (k - 1) * Real.Gamma (k - 1) := Real.Gamma_add_one hk1.ne'
        _ = (k - 1) * Real.Gamma ((k - 2) + 1) :=
          congrArg (fun s => (k - 1) * Real.Gamma s) (by ring)
        _ = _ := by rw [Real.Gamma_add_one hk2.ne', mul_assoc]
      have hpower : 0 < k ^ (k - 2) := Real.rpow_pos_of_pos hk0 _
      calc
        _ = (k ^ k / k ^ (k - 2)) * (Real.Gamma (k - 2) / Real.Gamma k) := by
          field_simp
        _ = _ := by
          rw [← Real.rpow_sub hk0, show k - (k - 2) = (2 : ℝ) by ring, Real.rpow_two, hgamma]
          field_simp

/-- The reciprocal-square expectation obeys the same uniform bound for a
convex mixture of shape-`k`, rate-`k` Gamma coordinates. -/
theorem deletion_inverse_second_gamma_mixture {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (w : J → ℝ) (Y : J → Ω → ℝ) {k : ℝ} (hk : 2 < k)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hlaw : ∀ j, MeasurePreserving (Y j) μ (gammaMeasure k k)) :
    (∫ ω, ((∑ j, w j * Y j ω) ^ 2)⁻¹ ∂μ) ≤ k ^ 2 / ((k - 1) * (k - 2)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := sub_pos.mpr hk
  have hGammaPos : ∀ᵐ x ∂gammaMeasure k k, 0 < x := by
    have hpdf : Measurable (gammaPDF k k) := (measurable_gammaPDFReal k k).ennreal_ofReal
    rw [gammaMeasure, ae_withDensity_iff hpdf]
    filter_upwards [] with x hx
    by_contra! hx0
    apply hx
    rcases hx0.lt_or_eq with hneg | rfl
    · exact gammaPDF_of_neg hneg
    · simp [gammaPDF, gammaPDFReal, Real.zero_rpow hk1.ne']
  have hPos : ∀ᵐ ω ∂μ, ∀ j, 0 < Y j ω := by
    rw [ae_all_iff]
    intro j
    rw [← ae_map_iff (hlaw j).aemeasurable measurableSet_Ioi, (hlaw j).map_eq]
    exact hGammaPos
  have hGammaInt : Integrable (fun x : ℝ => (x ^ 2)⁻¹) (gammaMeasure k k) := by
    by_contra h
    have heq := integral_undef h
    rw [deletion_gamma_inverse_second hk] at heq
    exact (show 0 < k ^ 2 / ((k - 1) * (k - 2)) by positivity).ne' heq
  have hInt (j : J) : Integrable (fun ω => (Y j ω ^ 2)⁻¹) μ :=
    ((hlaw j).integrable_comp hGammaInt.aestronglyMeasurable).mpr hGammaInt
  have hMoment (j : J) : (∫ ω, (Y j ω ^ 2)⁻¹ ∂μ) = k ^ 2 / ((k - 1) * (k - 2)) := by
    rw [← deletion_gamma_inverse_second hk, ← (hlaw j).map_eq,
      integral_map (hlaw j).aemeasurable (by fun_prop)]
  have hjensen : ∀ᵐ ω ∂μ, ((∑ j, w j * Y j ω) ^ 2)⁻¹ ≤ ∑ j, w j * (Y j ω ^ 2)⁻¹ := by
    filter_upwards [hPos] with ω hω
    simpa only [show (-2 : ℤ) = -(↑(2 : ℕ)) by norm_num, zpow_neg, zpow_natCast] using
      Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w (fun j => Y j ω) (fun j _ => hw j)
        hsum (fun j _ => hω j) (-2)
  have hRhs : Integrable (fun ω => ∑ j, w j * (Y j ω ^ 2)⁻¹) μ :=
    integrable_finsetSum _ fun j _ => (hInt j).const_mul _
  have hMeas (j : J) : Measurable (Y j) := (hlaw j).measurable
  have hLhs : Integrable (fun ω => ((∑ j, w j * Y j ω) ^ 2)⁻¹) μ := by
    refine hRhs.mono' (by fun_prop) ?_
    filter_upwards [hjensen] with ω hω
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ ((∑ j, w j * Y j ω) ^ 2)⁻¹)] using hω
  calc
    _ ≤ ∫ ω, ∑ j, w j * (Y j ω ^ 2)⁻¹ ∂μ := integral_mono_ae hLhs hRhs hjensen
    _ = (∑ j, w j) * (k ^ 2 / ((k - 1) * (k - 2))) := by
      rw [integral_finsetSum _ (fun j _ => (hInt j).const_mul _), Finset.sum_mul]
      simp only [integral_const_mul, hMoment]
    _ = _ := by rw [hsum, one_mul]

section Wick

open QICLean.ComplexGaussian

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The product of the normalized real tilt factors, grouped by complex coordinate. -/
noncomputable def deletionComplexTiltWeight (u : I → ℝ≥0) (g : Sample I) : ℝ :=
  ∏ j, (1 + (u j : ℝ)) * Real.exp (-(u j : ℝ) * ‖coordinate j g‖ ^ 2)

omit [DecidableEq I] in
/-- Rescale both real coordinates underlying the same circular complex Gaussian. -/
noncomputable def deletionGaussianScale (u : I → ℝ≥0) (g : Sample I) : Sample I :=
  WithLp.toLp 2 fun j => (√(1 + (u j.1 : ℝ)))⁻¹ * g j

omit [DecidableEq I] in
private theorem deletionGaussianScale_coordinate (u : I → ℝ≥0) (j : I) (g : Sample I) :
    coordinate j (deletionGaussianScale u g) =
      ((√(1 + (u j : ℝ)))⁻¹ : ℝ) * coordinate j g := by
  rw [coordinate_apply, coordinate_apply]
  let s : ℝ := (√(1 + (u j : ℝ)))⁻¹
  change (((s * g (j, 0) : ℝ) : ℂ) + Complex.I * ((s * g (j, 1) : ℝ) : ℂ)) /
    (Real.sqrt 2 : ℂ) = (s : ℂ) * ((((g (j, 0) : ℝ) : ℂ) + Complex.I * ((g (j, 1) : ℝ) : ℂ)) /
      (Real.sqrt 2 : ℂ))
  simp only [Complex.ofReal_mul]
  ring

omit [DecidableEq I] in
private theorem deletionComplexTiltWeight_reindex (u : I → ℝ≥0) (y : I × Fin 2 → ℝ) :
    (∏ j : I × Fin 2, deletionTiltWeight (u j.1) (y j)) =
      deletionComplexTiltWeight u (WithLp.toLp 2 y) := by
  rw [Fintype.prod_prod_type, deletionComplexTiltWeight]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two, norm_coordinate_sq]
  change deletionTiltWeight (u j) (y (j, 0)) * deletionTiltWeight (u j) (y (j, 1)) =
    (1 + (u j : ℝ)) * Real.exp (-(u j : ℝ) * ((y (j, 0) ^ 2 + y (j, 1) ^ 2) / 2))
  rw [deletionTiltWeight, deletionTiltWeight, mul_mul_mul_comm, ← pow_two,
    Real.sq_sqrt (by positivity), ← Real.exp_add]
  congr 2
  ring

omit [DecidableEq I] in
/-- The normalized diagonal tilt of a circular complex Gaussian product law
is exactly the law obtained by deterministic coordinate rescaling. -/
theorem deletion_complex_gaussian_tilt (u : I → ℝ≥0) (f : Sample I → ℝ) (hf : Measurable f) :
    (∫ g, deletionComplexTiltWeight u g * f g ∂law I) =
      ∫ g, f (deletionGaussianScale u g) ∂law I := by
  let μ : Measure (I × Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  let ν : Measure (I × Fin 2 → ℝ) := Measure.pi fun j => gaussianReal 0 (1 + u j.1)⁻¹
  let scale (y : I × Fin 2 → ℝ) (j : I × Fin 2) := (√(1 + (u j.1 : ℝ)))⁻¹ * y j
  have hscale : Measurable scale := by
    unfold scale
    fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (I × Fin 2 → ℝ) → Sample I) := WithLp.measurable_toLp 2 _
  have hweight : Measurable (deletionComplexTiltWeight u) := by
    change Measurable (fun g => deletionComplexTiltWeight u g)
    simp only [deletionComplexTiltWeight, norm_coordinate_sq]
    fun_prop
  have hsampleScale : Measurable (deletionGaussianScale u) :=
    htoLp.comp (hscale.comp (WithLp.measurable_ofLp 2 _))
  have hmap : μ.map scale = ν := by
    simp only [μ, ν, scale]
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => _ * x)).aemeasurable)]
    congr 1
    funext j
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply Subtype.ext
    change ((√(1 + (u j.1 : ℝ)))⁻¹) ^ 2 = (1 + (u j.1 : ℝ))⁻¹
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hWeighted : Measurable (fun g => deletionComplexTiltWeight u g * f g) := hweight.mul hf
  have hScaled : Measurable (fun g => f (deletionGaussianScale u g)) := hf.comp hsampleScale
  have hRealTest : Measurable (fun y : I × Fin 2 → ℝ => f (WithLp.toLp 2 y)) := hf.comp htoLp
  rw [show law I = μ.map (WithLp.toLp 2) from map_pi_eq_stdGaussian.symm,
    integral_map htoLp.aemeasurable hWeighted.aestronglyMeasurable,
    integral_map htoLp.aemeasurable hScaled.aestronglyMeasurable]
  change (∫ y, deletionComplexTiltWeight u (WithLp.toLp 2 y) * f (WithLp.toLp 2 y) ∂μ) =
    ∫ y, f (WithLp.toLp 2 (scale y)) ∂μ
  simp_rw [← deletionComplexTiltWeight_reindex]
  rw [← integral_map hscale.aemeasurable hRealTest.aestronglyMeasurable, hmap,
    show ν = μ.withDensity (fun y => ENNReal.ofReal (∏ j, deletionTiltWeight (u j.1) (y j)))
      from (deletion_real_product_tilt (fun j : I × Fin 2 => u j.1)).symm]
  have hDensity : Measurable (fun y : I × Fin 2 → ℝ => ∏ j, deletionTiltWeight (u j.1) (y j)) := by
    simp only [deletionTiltWeight]
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hDensity.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun y => f (WithLp.toLp 2 y))]
  simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => deletionTiltWeight_nonneg _ _),
    smul_eq_mul]

omit [DecidableEq I] in
/-- The exact product normalizer of the complex Gaussian quadratic tilt
in the eigenbasis of the input density. -/
theorem deletion_laplace_normalizer (eigenvalue : I → ℝ) (hEigenvalue : ∀ j, 0 ≤ eigenvalue j)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * ∑ j, eigenvalue j * ‖coordinate j g‖ ^ 2)) ∂law I) =
      ∏ j, (1 + t * eigenvalue j)⁻¹ := by
  have hcoeff (j : I) : -(t * eigenvalue j) < 1 := by linarith [mul_nonneg ht (hEigenvalue j)]
  have hsum (g : Sample I) : (∑ j, -(t * eigenvalue j) * ‖coordinate j g‖ ^ 2) =
      -(t * ∑ j, eigenvalue j * ‖coordinate j g‖ ^ 2) := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
  have h := integral_exp_sum_mul_norm_coordinate_sq (fun j => -(t * eigenvalue j)) hcoeff
  simp_rw [hsum, sub_neg_eq_add] at h
  exact h

/-- A complex Gaussian quadratic form with its diagonal mean subtracted. -/
noncomputable def deletionCenteredQuadratic (C : I × I → ℂ) (g : Sample I) : ℂ :=
  ∑ a : I × I, C a * centered a.1 a.2 g

/-- The centered Wick second moment is exactly the squared coefficient norm.
For diagonal covariance the rescaling is absorbed into the coefficients. -/
theorem deletion_centered_quadratic_moment (C : I × I → ℂ) :
    (∫ g, deletionCenteredQuadratic C g * conj (deletionCenteredQuadratic C g) ∂law I) =
      ∑ a : I × I, C a * conj (C a) := by
  classical
  let f (a b : I × I) (g : Sample I) :=
    centered a.1 a.2 g * conj (centered b.1 b.2 g)
  have hInt (a b : I × I) : Integrable (fun g => (C a * conj (C b)) * f a b g) (law I) :=
    (integrable_centered_mul_conj a.1 a.2 b.1 b.2).const_mul _
  have hExpand (g : Sample I) : deletionCenteredQuadratic C g * conj (deletionCenteredQuadratic C g) =
      ∑ a : I × I, ∑ b : I × I, (C a * conj (C b)) * f a b g := by
    simp only [deletionCenteredQuadratic, map_sum, map_mul, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact mul_mul_mul_comm _ _ _ _
  have hDelta (a b : I × I) : delta a.1 b.1 * delta a.2 b.2 = if b = a then 1 else 0 := by
    by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
      simp [delta, h₁, h₂, Prod.ext_iff, eq_comm]
  simp_rw [hExpand]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hInt a b]
  simp_rw [integral_finsetSum _ fun b _ => hInt _ b, integral_const_mul]
  simp only [f, integral_centered_mul_conj, hDelta, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Reducing each Gaussian coordinate's standard deviation cannot increase the
variance of a centered quadratic form, with centering at the reduced covariance. -/
theorem deletion_centered_quadratic_scaling (C : I × I → ℂ) (s : I → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hs₁ : ∀ j, s j ≤ 1) :
    (∫ g, Complex.normSq
      (deletionCenteredQuadratic (fun a => (↑(s a.1 * s a.2) : ℂ) * C a) g) ∂law I) ≤
        ∑ a : I × I, Complex.normSq (C a) := by
  have h := deletion_centered_quadratic_moment (fun a => (↑(s a.1 * s a.2) : ℂ) * C a)
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, integral_complex_ofReal] at h
  rw [Complex.ofReal_injective h]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmul : s a.1 * s a.2 ≤ 1 := by
    simpa using mul_le_mul (hs₁ a.1) (hs₁ a.2) (hs a.2) (by norm_num : 0 ≤ (1 : ℝ))
  have hp : (s a.1 * s a.2) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg (hs a.1) (hs a.2)) hmul 2
  rw [Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hp

omit [DecidableEq I] in
/-- A quadratic form in the entries of the original Gaussian, with no centering. -/
noncomputable def deletionRawQuadratic (C : I × I → ℂ) (g : Sample I) : ℂ :=
  ∑ a : I × I, C a * (coordinate a.1 g * conj (coordinate a.2 g))

/-- The mean of a raw quadratic readout under the same normalized Gaussian
tilt is the trace of its coefficient matrix against the tilted covariance. -/
theorem deletion_tilted_quadratic_mean (C : I × I → ℂ) (u : I → ℝ≥0) :
    (∫ g, deletionComplexTiltWeight u g * (deletionRawQuadratic C g).re ∂law I) =
      ∑ j : I, (1 + (u j : ℝ))⁻¹ * (C (j, j)).re := by
  let s (j : I) := (√(1 + (u j : ℝ)))⁻¹
  let C' (a : I × I) := (↑(s a.1 * s a.2) : ℂ) * C a
  have hSq (j : I) : s j * s j = (1 + (u j : ℝ))⁻¹ := by
    dsimp only [s]
    rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
  have hEval (g : Sample I) : deletionRawQuadratic C (deletionGaussianScale u g) =
      deletionRawQuadratic C' g := by
    unfold deletionRawQuadratic
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [deletionGaussianScale_coordinate, C', s, Complex.ofReal_mul,
      map_mul, Complex.conj_ofReal]
    ring
  have hCoord (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    simp only [show coordinate i = fun g ↦ coordinate i g from rfl, coordinate_apply]
    fun_prop
  have hMeas : Measurable (fun g ↦ (deletionRawQuadratic C g).re) := by
    unfold deletionRawQuadratic
    fun_prop
  have hInt (a : I × I) : Integrable
      (fun g ↦ C' a * (coordinate a.1 g * conj (coordinate a.2 g))) (law I) :=
    ((memLp_coordinate_mul_conj a.1 a.2).integrable one_le_two).const_mul (C' a)
  let f (g : Sample I) := ∑ a : I × I, C' a * (coordinate a.1 g * conj (coordinate a.2 g))
  have hRe : (∫ g, (f g).re ∂law I) = (∫ g, f g ∂law I).re :=
    integral_re (integrable_finsetSum _ fun a _ ↦ hInt a)
  rw [deletion_complex_gaussian_tilt u _ hMeas]
  simp_rw [hEval]
  change (∫ g, (f g).re ∂law I) = _
  rw [hRe]
  dsimp only [f]
  rw [integral_finsetSum _ fun a _ ↦ hInt a]
  simp_rw [integral_const_mul, integral_coordinate_mul_conj]
  rw [Fintype.sum_prod_type]
  simp [delta, mul_ite, C', hSq, Complex.mul_re]

private theorem deletion_centered_quadratic_shifted_moment (C : I × I → ℂ) (b : ℂ) :
    (∫ g, Complex.normSq (deletionCenteredQuadratic C g + b) ∂law I) =
      (∑ a : I × I, Complex.normSq (C a)) + Complex.normSq b := by
  let q := deletionCenteredQuadratic C
  have hMem : MemLp q 2 (law I) := by
    change MemLp (fun g => ∑ a : I × I, C a * centered a.1 a.2 g) 2 (law I)
    exact memLp_finsetSum _ fun a _ => (memLp_centered a.1 a.2).const_mul _
  have hQInt := hMem.integrable one_le_two
  have hMean : (∫ g, q g ∂law I) = 0 := by
    simp only [q, deletionCenteredQuadratic]
    rw [integral_finsetSum _ fun a _ => (integrable_centered a.1 a.2).const_mul _]
    simp [integral_const_mul, integral_centered]
  have hNorm : Integrable (fun g => Complex.normSq (q g)) (law I) := by
    simpa only [Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq
  have hAdd : Integrable (fun g => Complex.normSq (q g) + Complex.normSq b) (law I) :=
    hNorm.add (integrable_const _)
  have hCross : Integrable (fun g => 2 * (q g * conj b).re) (law I) :=
    (hQInt.mul_const (conj b)).re.const_mul 2
  have hRe : (∫ g, (q g * conj b).re ∂law I) = (∫ g, q g * conj b ∂law I).re :=
    integral_re (hQInt.mul_const (conj b))
  have hSq := deletion_centered_quadratic_moment C
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, integral_complex_ofReal] at hSq
  change (∫ g, Complex.normSq (q g + b) ∂law I) = _
  simp_rw [Complex.normSq_add]
  rw [integral_add hAdd hCross, integral_add hNorm (integrable_const _), integral_const_mul,
    hRe, integral_mul_const, hMean, zero_mul,
    Complex.zero_re, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
    Complex.ofReal_injective hSq]

/-- The exact centered variance and squared mean under the actual diagonal
tilt, allowing nonzero tilted mean. This is the quadratic scalar identity
used when a rank-one denominator is selected by Jensen's inequality. -/
theorem deletion_tilted_quadratic_exact (C : I × I → ℂ) (u : I → ℝ≥0) :
    (∫ g, deletionComplexTiltWeight u g * Complex.normSq (deletionRawQuadratic C g) ∂law I) =
      (∑ a : I × I, (1 + (u a.1 : ℝ))⁻¹ * (1 + (u a.2 : ℝ))⁻¹ * Complex.normSq (C a)) +
        Complex.normSq (∑ j : I, (↑((1 + (u j : ℝ))⁻¹) : ℂ) * C (j, j)) := by
  let s (j : I) := (√(1 + (u j : ℝ)))⁻¹
  let scaled (a : I × I) := (↑(s a.1 * s a.2) : ℂ) * C a
  let b := ∑ j : I, (↑((1 + (u j : ℝ))⁻¹) : ℂ) * C (j, j)
  have hSq (j : I) : s j ^ 2 = (1 + (u j : ℝ))⁻¹ := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hTrace : ∑ a : I × I, scaled a * delta a.1 a.2 = b := by
    have hsqC (j : I) : (s j : ℂ) * (s j : ℂ) = (↑((1 + (u j : ℝ))⁻¹) : ℂ) := by
      exact_mod_cast ((pow_two (s j)).symm.trans (hSq j))
    rw [Fintype.sum_prod_type]
    simp [scaled, delta, mul_ite, hsqC, b]
  have hEval (g : Sample I) : deletionRawQuadratic C (deletionGaussianScale u g) =
      deletionCenteredQuadratic scaled g + b := by
    calc
      _ = ∑ a : I × I, scaled a * (coordinate a.1 g * conj (coordinate a.2 g)) := by
        unfold deletionRawQuadratic
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [deletionGaussianScale_coordinate, scaled, s, Complex.ofReal_mul,
          map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by
        simp only [deletionCenteredQuadratic, centered, mul_sub, Finset.sum_sub_distrib,
          hTrace, sub_add_cancel]
  have hCoord (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hMeas : Measurable (fun g => Complex.normSq (deletionRawQuadratic C g)) := by
    simp only [deletionRawQuadratic]
    fun_prop
  rw [deletion_complex_gaussian_tilt u _ hMeas]
  simp_rw [hEval]
  rw [deletion_centered_quadratic_shifted_moment]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [scaled, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, mul_pow, hSq]

/-- Actual Wick bound under the normalized diagonal tilt. The hypothesis is
zero mean against the tilted covariance, as supplied in `fd:sec:fullfrontier`
by a trace-free output observable on rows sharing the same input covariance. -/
theorem deletion_tilted_quadratic_bound (C : I × I → ℂ) (u : I → ℝ≥0)
    (hTrace : (∑ j : I, (((1 + (u j : ℝ))⁻¹ : ℝ) : ℂ) * C (j, j)) = 0) :
    (∫ g, deletionComplexTiltWeight u g * Complex.normSq (deletionRawQuadratic C g) ∂law I) ≤
      ∑ a : I × I, Complex.normSq (C a) := by
  let s (j : I) := (√(1 + (u j : ℝ)))⁻¹
  let scaled (a : I × I) := (↑(s a.1 * s a.2) : ℂ) * C a
  have hScaledTrace : ∑ a : I × I, scaled a * delta a.1 a.2 = 0 := by
    rw [Fintype.sum_prod_type]
    have hsq (j : I) : s j * s j = (1 + (u j : ℝ))⁻¹ := by
      dsimp [s]
      rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
    have hsqC (j : I) : (s j : ℂ) * (s j : ℂ) = (↑((1 + (u j : ℝ))⁻¹) : ℂ) := by
      exact_mod_cast hsq j
    simpa [scaled, delta, mul_ite, hsqC] using hTrace
  have hEval (g : Sample I) : deletionRawQuadratic C (deletionGaussianScale u g) =
      deletionCenteredQuadratic scaled g := by
    calc
      _ = ∑ a : I × I, scaled a * (coordinate a.1 g * conj (coordinate a.2 g)) := by
        unfold deletionRawQuadratic
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [deletionGaussianScale_coordinate, scaled, s, Complex.ofReal_mul,
          map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by
        simp only [deletionCenteredQuadratic, centered, mul_sub, Finset.sum_sub_distrib,
          hScaledTrace, sub_zero]
  have hCoord (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hMeas : Measurable (fun g => Complex.normSq (deletionRawQuadratic C g)) := by
    simp only [deletionRawQuadratic]
    fun_prop
  rw [deletion_complex_gaussian_tilt u _ hMeas]
  simp_rw [hEval]
  apply deletion_centered_quadratic_scaling C s
  · intro j
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · intro j
    have h : 1 ≤ √(1 + (u j : ℝ)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (u j).coe_nonneg (a := 1))
    exact inv_le_one_of_one_le₀ h

omit [DecidableEq I] in
/-- The coefficient contracted with one row observable and one input block. -/
noncomputable def deletionRowCoefficient {R : Type*} [Fintype R]
    (H : R × R → ℂ) (B : I × I → ℂ) (a : (R × I) × (R × I)) : ℂ :=
  H (a.1.1, a.2.1) * B (a.1.2, a.2.2) / (Fintype.card R : ℂ)

/-- The tilted Wick bound for one traceless row observable. The input tilt
covariance is identical on every row, so `Tr H = 0` supplies the centering.
The coefficient norm separates into the row and input Hilbert–Schmidt norms. -/
theorem deletion_tilted_row_observable_bound {R : Type*} [Fintype R] [DecidableEq R]
    (H : R × R → ℂ) (B : I × I → ℂ) (hTr : ∑ r : R, H (r, r) = 0) (u : I → ℝ≥0) :
    (∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g *
      Complex.normSq (deletionRawQuadratic (deletionRowCoefficient H B) g) ∂law (R × I)) ≤
      ((∑ r : R × R, Complex.normSq (H r)) * (∑ j : I × I, Complex.normSq (B j))) /
        (Fintype.card R : ℝ) ^ 2 := by
  have hTrace : (∑ a : R × I, (↑((1 + (u a.2 : ℝ))⁻¹) : ℂ) *
      deletionRowCoefficient H B (a, a)) = 0 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ r, H (r, r) * (∑ i, (↑((1 + (u i : ℝ))⁻¹) : ℂ) * B (i, i) / (Fintype.card R : ℂ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [deletionRowCoefficient, div_eq_mul_inv]
        ring
      _ = _ := by rw [← Finset.sum_mul, hTr, zero_mul]
  calc
    _ ≤ ∑ a : (R × I) × (R × I), Complex.normSq (deletionRowCoefficient H B a) :=
      deletion_tilted_quadratic_bound (deletionRowCoefficient H B) (fun a => u a.2) hTrace
    _ = (∑ a : (R × R) × (I × I), (Complex.normSq (H a.1) * Complex.normSq (B a.2)) /
        (Fintype.card R : ℝ) ^ 2) := by
      apply Fintype.sum_equiv (Equiv.prodProdProdComm R I R I)
      intro a
      simp [deletionRowCoefficient, Complex.normSq_mul, Complex.normSq_natCast,
        Equiv.prodProdProdComm, pow_two]
    _ = _ := by
      rw [← Finset.sum_div, Fintype.sum_prod_type]
      change (∑ r, ∑ j, Complex.normSq (H r) * Complex.normSq (B j)) / _ = _
      rw [← Fintype.sum_mul_sum]

end Wick

section LaplaceAveraging

private theorem deletion_inverse_second_lintegral {z : ℝ} (hz : 0 < z) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-(t * z)))) =
      ENNReal.ofReal ((z ^ 2)⁻¹) := by
  have hValue : (∫ t : ℝ in Ioi 0, t * Real.exp (-(t * z))) = (z ^ 2)⁻¹ := by
    simpa only [mul_comm z] using deletion_inverse_second_laplace hz
  have hInt : IntegrableOn (fun t : ℝ => t * Real.exp (-(t * z))) (Ioi 0) := by
    by_contra h
    have hzero := integral_undef h
    rw [hValue] at hzero
    exact (show ((z ^ 2)⁻¹ : ℝ) ≠ 0 by positivity) hzero
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun t => t * Real.exp (-(t * z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mem_Ioi.mp ht).le (Real.exp_nonneg _)
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t * Real.exp (-(t * z))) := by
      apply lintegral_congr
      intro t
      calc
        _ = ENNReal.ofReal (Real.exp (-(t * z))) * ENNReal.ofReal t := mul_comm _ _
        _ = ENNReal.ofReal (Real.exp (-(t * z)) * t) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
        _ = _ := congrArg _ (mul_comm _ _)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm.trans (congrArg _ hValue)

/-- Tonelli transfer for the reciprocal-square Laplace representation. -/
theorem deletion_weighted_inverse_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (z : Ω → ℝ) (F : Ω → ℝ≥0∞)
    (hz : Measurable z) (hF : Measurable F) (hPos : ∀ᵐ ω ∂μ, 0 < z ω) :
    (∫⁻ ω, F ω * ENNReal.ofReal ((z ω ^ 2)⁻¹) ∂μ) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t * ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  change _ = ∫⁻ t, ENNReal.ofReal t * (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ) ∂ν
  calc
    _ = ∫⁻ ω, (∫⁻ t, F ω * (ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-(t * z ω)))) ∂ν) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hPos] with ω hω
      rw [lintegral_const_mul _ (by fun_prop), deletion_inverse_second_lintegral hω]
    _ = ∫⁻ t, (∫⁻ ω, F ω * (ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-(t * z ω)))) ∂μ) ∂ν := by
      apply lintegral_lintegral_swap
      change AEMeasurable (fun p : Ω × ℝ => _) _
      fun_prop
    _ = _ := by
      apply lintegral_congr
      intro t
      simp_rw [mul_left_comm (F _) (ENNReal.ofReal t)]
      rw [lintegral_const_mul _ (by fun_prop)]

/-- A uniform quadratic-tilt bound integrates against the same inverse-second
moment as the bare denominator. This handles the dependence of the numerator
and denominator on a single Gaussian sample. -/
theorem deletion_inverse_second_from_tilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (z : Ω → ℝ) (F : Ω → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hz : Measurable z) (hF : Measurable F) (hPos : ∀ᵐ ω ∂μ, 0 < z ω)
    (hTilt : ∀ t : ℝ, 0 < t →
      (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ) ≤
        C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ) :
    (∫⁻ ω, F ω * ENNReal.ofReal ((z ω ^ 2)⁻¹) ∂μ) ≤ C * ∫⁻ ω, ENNReal.ofReal ((z ω ^ 2)⁻¹) ∂μ := by
  rw [deletion_weighted_inverse_laplace μ z F hz hF hPos]
  have hBare := deletion_weighted_inverse_laplace μ z (fun _ => 1) hz measurable_const hPos
  simp only [one_mul] at hBare
  rw [hBare, ← lintegral_const_mul' C _ hC]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hTilt t ht) (zero_le : 0 ≤ ENNReal.ofReal t)

end LaplaceAveraging

private theorem deletion_add_rpow_integral {a : ℝ} (ha : a < -1) :
    (∫ x : ℝ in Ioi 0, (x + 1) ^ a) = -(a + 1)⁻¹ := by
  have hderiv (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => (t + 1) ^ (a + 1) / (a + 1)) ((x + 1) ^ a) x := by
    convert! (((hasDerivAt_id x).add_const 1).rpow_const _).div_const (a + 1) using 1
    · simp [show a + 1 ≠ 0 by linarith]
    · left
      linarith [mem_Ici.mp hx, id_eq x]
  have hLim : Tendsto (fun t : ℝ => (t + 1) ^ (a + 1) / (a + 1)) atTop
      (nhds (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id) |>.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_add_rpow_Ioi_of_lt ha (by norm_num : -(1 : ℝ) < 0)) hLim]
  simp [one_div]

/-- The normalizing integral for the Ward reference density after the change
of variables `x = t λ_max`. The inverse-square denominator uses the same integral. -/
theorem deletion_reference_normalizer {k : ℝ} (hk : 2 < k) :
    (∫ x : ℝ in Ioi 0, x * (x + 1) ^ (-k)) = ((k - 1) * (k - 2))⁻¹ := by
  have hInt₁ := integrableOn_add_rpow_Ioi_of_lt (a := 1 - k) (by linarith) (by norm_num : -(1 : ℝ) < 0)
  have hInt₂ := integrableOn_add_rpow_Ioi_of_lt (a := -k) (by linarith) (by norm_num : -(1 : ℝ) < 0)
  have h (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      x * (x + 1) ^ (-k) = (x + 1) ^ (1 - k) - (x + 1) ^ (-k) := by
    have hp : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
    rw [sub_eq_add_neg (1 : ℝ) k, Real.rpow_add hp, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_sub hInt₁ hInt₂,
    deletion_add_rpow_integral (a := 1 - k) (by linarith),
    deletion_add_rpow_integral (a := -k) (by linarith)]
  have h₁ : k - 1 ≠ 0 := by linarith
  have h₂ : k - 2 ≠ 0 := by linarith
  have h₃ : 1 - k + 1 ≠ 0 := by linarith
  have h₄ : -k + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The expectation of `x/(1+x)` under the Ward reference density is exactly
`2/k`. The numerator below is the density times that factor. -/
theorem deletion_reference_mean {k : ℝ} (hk : 2 < k) :
    (∫ x : ℝ in Ioi 0, x ^ 2 * (x + 1) ^ (-k - 1)) =
      (2 / k) * ∫ x : ℝ in Ioi 0, x * (x + 1) ^ (-k) := by
  have hInt₁ := integrableOn_add_rpow_Ioi_of_lt (a := 1 - k) (by linarith) (by norm_num : -(1 : ℝ) < 0)
  have hInt₂ := integrableOn_add_rpow_Ioi_of_lt (a := -k) (by linarith) (by norm_num : -(1 : ℝ) < 0)
  have hInt₃ := integrableOn_add_rpow_Ioi_of_lt (a := -k - 1) (by linarith) (by norm_num : -(1 : ℝ) < 0)
  have hInt₂' : IntegrableOn (fun x : ℝ => 2 * (x + 1) ^ (-k)) (Ioi 0) := hInt₂.const_mul 2
  have hSub : IntegrableOn (fun x : ℝ => (x + 1) ^ (1 - k) - 2 * (x + 1) ^ (-k)) (Ioi 0) :=
    hInt₁.sub hInt₂'
  have h (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : x ^ 2 * (x + 1) ^ (-k - 1) =
      (x + 1) ^ (1 - k) - 2 * (x + 1) ^ (-k) + (x + 1) ^ (-k - 1) := by
    have hp : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
    rw [show (1 - k) = (2 : ℝ) + (-k - 1) by ring, Real.rpow_add hp, Real.rpow_two,
      show (-k) = (1 : ℝ) + (-k - 1) by ring, Real.rpow_add hp, Real.rpow_one]
    ring_nf
  rw [deletion_reference_normalizer hk, setIntegral_congr_fun measurableSet_Ioi h,
    integral_add hSub hInt₃, integral_sub hInt₁ hInt₂',
    integral_const_mul, deletion_add_rpow_integral (a := 1 - k) (by linarith),
    deletion_add_rpow_integral (a := -k) (by linarith),
    deletion_add_rpow_integral (a := -k - 1) (by linarith)]
  have h₀ : k ≠ 0 := by linarith
  have h₁ : k - 1 ≠ 0 := by linarith
  have h₂ : k - 2 ≠ 0 := by linarith
  have h₃ : 1 - k + 1 ≠ 0 := by linarith
  have h₄ : -k + 1 ≠ 0 := by linarith
  have h₅ : -k - 1 + 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem deletion_reference_integrable {k : ℝ} (hk : 2 < k) :
    IntegrableOn (fun x : ℝ => x * (x + 1) ^ (-k)) (Ioi 0) := by
  have hk₁ : 0 < k - 1 := by linarith
  have hk₂ : 0 < k - 2 := by linarith
  by_contra h
  have hzero := integral_undef h
  rw [deletion_reference_normalizer hk] at hzero
  exact (show ((k - 1) * (k - 2))⁻¹ ≠ 0 by positivity) hzero

/-- The diagonal coefficient of the scalar readout averaged against the
rank-one Laplace reference. Here `v = (x + 1)⁻¹` is the tilted variance. -/
theorem deletion_reference_diagonal_moment {k : ℝ} (hk : 2 < k) :
    (∫ x : ℝ in Ioi 0, x * (x + 1) ^ (-k) * ((x + 1)⁻¹ ^ 2 / k + (1 - (x + 1)⁻¹) ^ 2)) =
      ((k + 2) / k ^ 2) * ∫ x : ℝ in Ioi 0, x * (x + 1) ^ (-k) := by
  have h0 := deletion_reference_integrable hk
  have h1 : 2 < k + 1 := by linarith
  have h2 : 2 < k + 2 := by linarith
  have hInt₁ : IntegrableOn (fun x : ℝ => 2 * (x * (x + 1) ^ (-(k + 1)))) (Ioi 0) :=
    (deletion_reference_integrable h1).const_mul 2
  have hInt₂ : IntegrableOn (fun x : ℝ => (1 + 1 / k) * (x * (x + 1) ^ (-(k + 2)))) (Ioi 0) :=
    (deletion_reference_integrable h2).const_mul _
  have hSub : IntegrableOn (fun x : ℝ => x * (x + 1) ^ (-k) - 2 * (x * (x + 1) ^ (-(k + 1))))
      (Ioi 0) := h0.sub hInt₁
  have h (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      x * (x + 1) ^ (-k) * ((x + 1)⁻¹ ^ 2 / k + (1 - (x + 1)⁻¹) ^ 2) =
        x * (x + 1) ^ (-k) - 2 * (x * (x + 1) ^ (-(k + 1))) +
          (1 + 1 / k) * (x * (x + 1) ^ (-(k + 2))) := by
    have hp : 0 < x + 1 := by linarith [mem_Ioi.mp hx]
    have hv₁ : (x + 1) ^ (-(k + 1)) = (x + 1) ^ (-k) * (x + 1)⁻¹ := by
      rw [neg_add, Real.rpow_add hp, Real.rpow_neg_one]
    have hv₂ : (x + 1) ^ (-(k + 2)) = (x + 1) ^ (-k) * (x + 1)⁻¹ ^ 2 := by
      rw [neg_add, Real.rpow_add hp, Real.rpow_neg hp.le (2 : ℝ), Real.rpow_two, inv_pow]
    rw [hv₁, hv₂]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_add hSub hInt₂, integral_sub h0 hInt₁,
    integral_const_mul, integral_const_mul, deletion_reference_normalizer hk,
    deletion_reference_normalizer h1, deletion_reference_normalizer h2]
  have ha : k ≠ 0 := by linarith
  have hb : k - 1 ≠ 0 := by linarith
  have hc : k - 2 ≠ 0 := by linarith
  have hd : k + 1 - 1 ≠ 0 := by linarith
  have he : k + 1 - 2 ≠ 0 := by linarith
  have hf : k + 2 - 1 ≠ 0 := by linarith
  have hg : k + 2 - 2 ≠ 0 := by linarith
  field_simp
  ring

private theorem deletion_scaled_reference_integral {k : ℝ} (hk : 2 < k) :
    (∫ t : ℝ in Ioi 0, t * (1 + t / k) ^ (-k)) = k ^ 2 / ((k - 1) * (k - 2)) := by
  let f (x : ℝ) := x * (x + 1) ^ (-k)
  have hk0 : 0 < k := by linarith
  calc
    _ = k * ∫ t : ℝ in Ioi 0, f (k⁻¹ * t) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp [f]
      have hmul : k * (k⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul]
      calc
        _ = t * (k⁻¹ * t + 1) ^ (-k) := by
          congr 2
          ring
        _ = _ := by conv_rhs => rw [← mul_assoc, hmul]
    _ = _ := by
      rw [integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hk0), mul_zero, inv_inv, smul_eq_mul]
      change k * (k * ∫ t : ℝ in Ioi 0, t * (t + 1) ^ (-k)) = _
      rw [deletion_reference_normalizer hk]
      ring

/-- The positive-measure integral of the scaled rank-one denominator kernel. -/
theorem deletion_scaled_reference_lintegral {k : ℝ} (hk : 2 < k) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t * ENNReal.ofReal ((1 + t / k) ^ (-k))) =
      ENNReal.ofReal (k ^ 2 / ((k - 1) * (k - 2))) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := sub_pos.mpr hk
  have hInt : IntegrableOn (fun t : ℝ => t * (1 + t / k) ^ (-k)) (Ioi 0) := by
    by_contra h
    have hzero := integral_undef h
    rw [deletion_scaled_reference_integral hk] at hzero
    exact (show k ^ 2 / ((k - 1) * (k - 2)) ≠ 0 by positivity) hzero
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun t => t * (1 + t / k) ^ (-k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 := (mem_Ioi.mp ht).le
    exact mul_nonneg ht0 (Real.rpow_nonneg (by positivity) _)
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t * (1 + t / k) ^ (-k)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (ENNReal.ofReal_mul (mem_Ioi.mp ht).le).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm.trans
      (congrArg _ (deletion_scaled_reference_integral hk))

/-- The scaled exceptional scalar coefficient integrated over the actual
rank-one denominator kernel. -/
theorem deletion_scaled_reference_diagonal_lintegral {k : ℝ} (hk : 2 < k) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (t * (1 + t / k) ^ (-k) * ((1 + t / k)⁻¹ ^ 2 / k + (1 - (1 + t / k)⁻¹) ^ 2))) =
      ENNReal.ofReal ((k + 2) / ((k - 1) * (k - 2))) := by
  let f (x : ℝ) := x * (x + 1) ^ (-k) * ((x + 1)⁻¹ ^ 2 / k + (1 - (x + 1)⁻¹) ^ 2)
  let g (t : ℝ) := t * (1 + t / k) ^ (-k) * ((1 + t / k)⁻¹ ^ 2 / k + (1 - (1 + t / k)⁻¹) ^ 2)
  have hk0 : 0 < k := by linarith
  have hk₁ : 0 < k - 1 := by linarith
  have hk₂ : 0 < k - 2 := by linarith
  have hScale (t : ℝ) : g t = k * f (k⁻¹ * t) := by
    dsimp only [g, f]
    rw [show 1 + t / k = k⁻¹ * t + 1 by ring]
    have hmul : k * (k⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul]
    conv_rhs => rw [← mul_assoc, ← mul_assoc, hmul]
  have hIntVal : (∫ t : ℝ in Ioi 0, g t) = (k + 2) / ((k - 1) * (k - 2)) := by
    simp_rw [hScale]
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hk0),
      inv_inv, mul_zero, smul_eq_mul]
    unfold f
    rw [deletion_reference_diagonal_moment hk, deletion_reference_normalizer hk]
    field_simp
  have hInt : IntegrableOn g (Ioi 0) := by
    by_contra h
    have hzero := integral_undef h
    rw [hIntVal] at hzero
    exact (show (k + 2) / ((k - 1) * (k - 2)) ≠ 0 by positivity) hzero
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold g
    have ht0 := (mem_Ioi.mp ht).le
    positivity
  change (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (g t)) = _
  exact (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm.trans (congrArg _ hIntVal)

section ReplicatedReadout

open QICLean.ComplexGaussian

variable {R I : Type*} [Fintype R] [Fintype I]

/-- The Gaussian trace readout in an input eigenbasis, with the same
eigenvalues on all `k` rows, where `k = card R`. -/
noncomputable def deletionTraceReadout (eigenvalue : I → ℝ) (g : Sample (R × I)) : ℝ :=
  (Fintype.card R : ℝ)⁻¹ * ∑ j : R × I, eigenvalue j.2 * ‖coordinate j g‖ ^ 2

/-- The readout from one input column of the Gaussian matrix. -/
noncomputable def deletionColumnReadout (g : Sample (R × I)) (i : I) : ℝ :=
  (Fintype.card R : ℝ)⁻¹ * ∑ r : R, ‖coordinate (r, i) g‖ ^ 2

theorem deletionTraceReadout_eq_column_average (eigenvalue : I → ℝ) (g : Sample (R × I)) :
    deletionTraceReadout eigenvalue g = ∑ j, eigenvalue j * deletionColumnReadout g j := by
  unfold deletionTraceReadout deletionColumnReadout
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * (∑ r : R, eigenvalue i * ‖coordinate (r, i) g‖ ^ 2) = _
  rw [← Finset.mul_sum, mul_left_comm]

/-- Pointwise Jensen reduction of the scalar denominator to rank-one ones. -/
theorem deletion_inverse_second_le_column_average (eigenvalue : I → ℝ) (g : Sample (R × I))
    (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1)
    (hPos : ∀ j, 0 < deletionColumnReadout g j) :
    (deletionTraceReadout eigenvalue g ^ 2)⁻¹ ≤
      ∑ j, eigenvalue j * (deletionColumnReadout g j ^ 2)⁻¹ := by
  rw [deletionTraceReadout_eq_column_average]
  simpa only [show (-2 : ℤ) = -(↑(2 : ℕ)) by norm_num, zpow_neg, zpow_natCast] using
    Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ eigenvalue (deletionColumnReadout g)
      (fun j _ => hEigenvalue j) hSum (fun j _ => hPos j) (-2)

/-- A normalized nonnegative input spectrum makes the Gaussian readout positive
almost surely. One positive eigenvalue and one real Gaussian coordinate suffice. -/
theorem deletion_trace_readout_ae_pos (eigenvalue : I → ℝ)
    (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1) (hR : 0 < Fintype.card R) :
    ∀ᵐ g ∂law (R × I), 0 < deletionTraceReadout eigenvalue g := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < eigenvalue i := by
    by_contra! h
    have hle : ∑ i, eigenvalue i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  let r : R := Classical.choice (Fintype.card_pos_iff.mp hR)
  let j : R × I := (r, i)
  have hMeas : Measurable (fun g : Sample (R × I) => g (j, 0)) :=
    (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)
  have hRealSet : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  have hCoordinate : ∀ᵐ g ∂law (R × I), g (j, 0) ≠ 0 := by
    change ∀ᵐ g ∂law (R × I), g (j, 0) ∈ {x : ℝ | x ≠ 0}
    rw [law, ← map_pi_eq_stdGaussian,
      ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable (hRealSet.preimage hMeas)]
    let μ : Measure (((R × I) × Fin 2) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    change ∀ᵐ y ∂μ, y (j, 0) ∈ {x : ℝ | x ≠ 0}
    have hEval := measurePreserving_eval (fun _ : (R × I) × Fin 2 => gaussianReal 0 1) (j, 0)
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply (ae_map_iff hEval.aemeasurable hRealSet).mp
    rw [hEval.map_eq]
    exact (gaussianReal 0 1).ae_ne 0
  filter_upwards [hCoordinate] with g hg
  have hSq : 0 < ‖coordinate j g‖ ^ 2 := by
    rw [norm_coordinate_sq]
    have h0 : 0 < g (j, 0) ^ 2 := sq_pos_of_ne_zero hg
    positivity
  unfold deletionTraceReadout
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hR))
    (Finset.sum_pos' (fun q _ => mul_nonneg (hEigenvalue q.2) (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos hi hSq⟩)

private theorem deletion_trace_readout_scale (eigenvalue : I → ℝ) (g : Sample (R × I)) (t : ℝ) :
    t * deletionTraceReadout eigenvalue g =
      ∑ j : R × I, (t / Fintype.card R * eigenvalue j.2) * ‖coordinate j g‖ ^ 2 := by
  rw [deletionTraceReadout, ← mul_assoc, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun j => by simp only [div_eq_mul_inv, mul_assoc]

private theorem deletion_product_one_add_lower {J : Type*} (A : J → ℝ) (hs : ∀ i, 0 ≤ A i)
    (S : Finset J) : 1 + (∑ i ∈ S, A i) ≤ ∏ i ∈ S, (1 + A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 + A i) * (1 + ∑ j ∈ S, A j) := by
        have hn : 0 ≤ ∑ j ∈ S, A j := Finset.sum_nonneg fun j _ => hs j
        nlinarith only [mul_nonneg (hs i) hn]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hs i])

/-- The replicated Gaussian Laplace transform is bounded by the rank-one
reference using only nonnegative eigenvalues of sum one. -/
theorem deletion_trace_readout_laplace_bound (eigenvalue : I → ℝ)
    (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1)
    (hR : 0 < Fintype.card R) {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * deletionTraceReadout (R := R) eigenvalue g)) ∂law (R × I)) ≤
      (1 + t / Fintype.card R) ^ (-(Fintype.card R : ℝ)) := by
  let k : ℝ := Fintype.card R
  have hk : 0 < k := Nat.cast_pos.mpr hR
  have htk : 0 ≤ t / k := div_nonneg ht hk.le
  have hLaplace := deletion_laplace_normalizer (fun j : R × I => eigenvalue j.2 / k)
    (fun j => div_nonneg (hEigenvalue _) hk.le) ht
  have hProd : 1 + t / k ≤ ∏ j : I, (1 + t / k * eigenvalue j) := by
    have h := deletion_product_one_add_lower (fun j => t / k * eigenvalue j)
      (fun j => mul_nonneg htk (hEigenvalue j)) Finset.univ
    rwa [← Finset.mul_sum, hSum, mul_one] at h
  have hReplicated : (∫ g, Real.exp (-(t * deletionTraceReadout (R := R) eigenvalue g)) ∂law (R × I)) =
      (∏ j : I, (1 + t / k * eigenvalue j)⁻¹) ^ Fintype.card R := by
    have hEuler (j : I) : t * (eigenvalue j / k) = t / k * eigenvalue j := by ring
    simp_rw [hEuler] at hLaplace
    have hExpand (g : Sample (R × I)) : t * deletionTraceReadout eigenvalue g =
        t * ∑ j : R × I, (eigenvalue j.2 / k) * ‖coordinate j g‖ ^ 2 := by
      rw [deletion_trace_readout_scale, Finset.mul_sum]
      simp_rw [← mul_assoc, hEuler]
      rfl
    simp_rw [← hExpand] at hLaplace
    exact hLaplace.trans (by rw [Fintype.prod_prod_type]; simp)
  rw [hReplicated, Finset.prod_inv_distrib, inv_pow, Real.rpow_neg (by positivity : 0 ≤ 1 + t / k),
    Real.rpow_natCast]
  exact inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hProd _)

/-- The inverse second moment of the actual replicated diagonal Gaussian
readout, derived from Laplace comparison to the rank-one reference. -/
theorem deletion_trace_readout_inverse_second (eigenvalue : I → ℝ)
    (hEigenvalue : ∀ j, 0 ≤ eigenvalue j) (hSum : ∑ j, eigenvalue j = 1)
    (hR : 2 < Fintype.card R) :
    (∫⁻ g, ENNReal.ofReal ((deletionTraceReadout (R := R) eigenvalue g ^ 2)⁻¹) ∂law (R × I)) ≤
      ENNReal.ofReal ((Fintype.card R : ℝ) ^ 2 / ((Fintype.card R - 1) * (Fintype.card R - 2))) := by
  let k : ℝ := Fintype.card R
  have hk2 : 2 < k := by
    change (2 : ℝ) < (Fintype.card R : ℝ)
    exact_mod_cast hR
  have hk : 0 < k := by linarith
  have hPos := deletion_trace_readout_ae_pos (R := R) eigenvalue hEigenvalue hSum (by omega)
  have hMeas : Measurable (deletionTraceReadout (R := R) eigenvalue) := by
    change Measurable (fun g => deletionTraceReadout eigenvalue g)
    simp only [deletionTraceReadout, norm_coordinate_sq]
    fun_prop
  have hTonelli := deletion_weighted_inverse_laplace (law (R × I))
    (deletionTraceReadout eigenvalue) (fun _ => 1) hMeas measurable_const hPos
  simp only [one_mul] at hTonelli
  rw [hTonelli, ← deletion_scaled_reference_lintegral hk2]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 := (mem_Ioi.mp ht).le
  have hInt : Integrable (fun g => Real.exp (-(t * deletionTraceReadout (R := R) eigenvalue g)))
      (law (R × I)) := by
    simp_rw [deletion_trace_readout_scale, ← Finset.sum_neg_distrib, ← neg_mul]
    apply integrable_exp_sum_mul_norm_coordinate_sq
    intro j
    linarith [mul_nonneg (div_nonneg ht0 hk.le) (hEigenvalue j.2)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (deletion_trace_readout_laplace_bound (R := R)
      eigenvalue hEigenvalue hSum (by omega) ht0)) (zero_le : 0 ≤ ENNReal.ofReal t)

/-- The normalized one-row-observable estimate in the eigenbasis of the
input. Summing this bound over traceless output observables produces the
matrix charge in `fd:sec:fullfrontier`. -/
theorem deletion_row_observable_inverse_second [DecidableEq R] [DecidableEq I]
    (H : R × R → ℂ) (B : I × I → ℂ) (hTr : ∑ r : R, H (r, r) = 0)
    (eigenvalue : I → ℝ) (hEigenvalue : ∀ j, 0 ≤ eigenvalue j)
    (hSum : ∑ j, eigenvalue j = 1) (hR : 2 < Fintype.card R) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionRawQuadratic (deletionRowCoefficient H B) g) *
      (deletionTraceReadout eigenvalue g ^ 2)⁻¹) ∂law (R × I)) ≤
      ENNReal.ofReal (((∑ r : R × R, Complex.normSq (H r)) * ∑ j : I × I, Complex.normSq (B j)) /
        (((Fintype.card R : ℝ) - 1) * ((Fintype.card R : ℝ) - 2))) := by
  let k : ℝ := Fintype.card R
  let μ := law (R × I)
  let z := deletionTraceReadout (R := R) eigenvalue
  let C := deletionRowCoefficient H B
  let f (g : Sample (R × I)) := Complex.normSq (deletionRawQuadratic C g)
  let A := ((∑ r : R × R, Complex.normSq (H r)) * ∑ j : I × I, Complex.normSq (B j)) / k ^ 2
  have hk : 0 < k := Nat.cast_pos.mpr (by omega)
  have hPos : ∀ᵐ g ∂μ, 0 < z g :=
    deletion_trace_readout_ae_pos eigenvalue hEigenvalue hSum (by omega)
  have hA : 0 ≤ A := by
    exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg (H r))
      (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (B j))) (sq_nonneg k)
  have hf0 (g : Sample (R × I)) : 0 ≤ f g := Complex.normSq_nonneg _
  have hCoord (i : R × I) : Measurable (coordinate i : Sample (R × I) → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hf : Measurable f := by
    simp only [f, deletionRawQuadratic]
    fun_prop
  have hz : Measurable z := by
    change Measurable (fun g => deletionTraceReadout eigenvalue g)
    simp only [deletionTraceReadout, norm_coordinate_sq]
    fun_prop
  have hMem : MemLp (deletionRawQuadratic C) 2 μ := by
    change MemLp (fun g => deletionRawQuadratic C g) 2 μ
    simp only [deletionRawQuadratic]
    exact memLp_finsetSum _ fun a _ => (memLp_coordinate_mul_conj a.1 a.2).const_mul _
  have hInt : Integrable f μ := by
    simpa only [f, Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq
  have hTilt (t : ℝ) (ht : 0 < t) :
      (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ) ≤
        ENNReal.ofReal A * ∫⁻ g, ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ := by
    let u (j : I) : ℝ≥0 := ⟨t / k * eigenvalue j, mul_nonneg (div_nonneg ht.le hk.le) (hEigenvalue j)⟩
    let mass := ∏ j : R × I, (1 + (u j.2 : ℝ))
    let e (g : Sample (R × I)) := Real.exp (-(t * z g))
    have he0 (g : Sample (R × I)) : 0 ≤ e g := Real.exp_nonneg _
    have he1 : ∀ᵐ g ∂μ, e g ≤ 1 := by
      filter_upwards [hPos] with g hg
      exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ht.le hg.le])
    have heMeas : Measurable e := by unfold e; fun_prop
    have heInt : Integrable e μ := by
      refine (integrable_const (1 : ℝ)).mono' heMeas.aestronglyMeasurable ?_
      filter_upwards [he1] with g hg
      simpa only [Real.norm_of_nonneg (he0 g)] using hg
    have hfeInt : Integrable (fun g => f g * e g) μ := by
      refine hInt.mono' (hf.mul heMeas).aestronglyMeasurable ?_
      filter_upwards [he1] with g hg
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 g) (he0 g))]
      exact mul_le_of_le_one_right (hf0 g) hg
    have hMassPos : 0 < mass := by unfold mass; positivity
    have hWeight (g : Sample (R × I)) :
        deletionComplexTiltWeight (fun j : R × I => u j.2) g = mass * e g := by
      unfold deletionComplexTiltWeight mass e
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      have h := deletion_trace_readout_scale eigenvalue g t
      simp only [u, z, neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg h.symm
    have hMass : mass * ∫ g, e g ∂μ = 1 := by
      have h := deletion_complex_gaussian_tilt (fun j : R × I => u j.2) (fun _ => 1) measurable_const
      simpa only [hWeight, mul_one, integral_const_mul, integral_const, probReal_univ, one_smul] using h
    have hW := deletion_tilted_row_observable_bound H B hTr u
    change (∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g ∂μ) ≤ A at hW
    have hReal : (∫ g, f g * e g ∂μ) ≤ A * ∫ g, e g ∂μ := by
      apply (mul_le_mul_iff_right₀ hMassPos).mp
      calc
        mass * (∫ g, f g * e g ∂μ) =
            ∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g ∂μ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun g => by
            change mass * (f g * e g) = deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g
            rw [hWeight]
            ring
        _ ≤ A := hW
        _ = _ := by rw [mul_left_comm, hMass, mul_one]
    change (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (e g) ∂μ) ≤
      ENNReal.ofReal A * ∫⁻ g, ENNReal.ofReal (e g) ∂μ
    have hfe (g : Sample (R × I)) : ENNReal.ofReal (f g) * ENNReal.ofReal (e g) =
        ENNReal.ofReal (f g * e g) := (ENNReal.ofReal_mul (hf0 g)).symm
    simp_rw [hfe]
    rw [← ofReal_integral_eq_lintegral_ofReal hfeInt
      (ae_of_all _ fun g => mul_nonneg (hf0 g) (he0 g)),
      ← ofReal_integral_eq_lintegral_ofReal heInt (ae_of_all _ he0), ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hReal
  change (∫⁻ g, ENNReal.ofReal (f g * (z g ^ 2)⁻¹) ∂μ) ≤ _
  simp_rw [ENNReal.ofReal_mul (hf0 _)]
  calc
    _ ≤ ENNReal.ofReal A * ∫⁻ g, ENNReal.ofReal ((z g ^ 2)⁻¹) ∂μ :=
      deletion_inverse_second_from_tilt μ z (fun g => ENNReal.ofReal (f g)) ENNReal.ofReal_ne_top
        hz hf.ennreal_ofReal hPos hTilt
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (k ^ 2 / ((k - 1) * (k - 2))) :=
      mul_le_mul_of_nonneg_left (deletion_trace_readout_inverse_second eigenvalue hEigenvalue hSum hR) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      unfold A
      field_simp
      rfl

end ReplicatedReadout

/-- A finite bound on a nonnegative deletion readout controls its ordinary expectation. -/
theorem deletion_integrable_and_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hC : 0 ≤ C)
    (hBound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hfAe := ae_of_all μ hf₀
  have hInt : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hfAe).mpr (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hfAe,
    ENNReal.toReal_ofReal (integral_nonneg hf₀), ENNReal.toReal_ofReal hC] at h
  exact ⟨hInt, h⟩

/-- A symmetric matrix with nonnegative entries is bounded in quadratic form
by any uniform row-sum bound. The Ward calculation uses this on its
mixed, centered diagonal Gram matrix. -/
theorem deletion_ward_row_sum_bound {J : Type*} [Fintype J]
    (M : J → J → ℝ) (R : ℝ) (x : J → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hSymm : ∀ i j, M i j = M j i)
    (hRow : ∀ i, ∑ j, M i j ≤ R) :
    (∑ i, ∑ j, M i j * (x i * x j)) ≤ R * ∑ i, x i ^ 2 := by
  have hSwap : (∑ i, ∑ j, M i j * x j ^ 2) = ∑ i, ∑ j, M i j * x i ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [hSymm j i]
  calc
    _ ≤ ∑ i, ∑ j, (M i j * x i ^ 2 + M i j * x j ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by nlinarith [sq_nonneg (x i - x j)]
      have := mul_le_mul_of_nonneg_left h (hM i j)
      linarith only [this]
    _ = ∑ i, ∑ j, M i j * x i ^ 2 := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, hSwap]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)

end PEPSProofs
