import PEPSProofs.BiasConstantScalar
import PEPSProofs.GaussianDeletion

/-! Laplace transform of the shifted Gaussian denominator in
`bias:eq:scalarmeaninverse`, with the paper's a = ρ². -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped NNReal

namespace PEPSProofs.BiasConstant

private theorem real_coordinate_mgf (b : ℝ) :
    (∫ z : Sample (Fin 2), Real.exp (b * z (0, 0)) ∂law (Fin 2)) = Real.exp (b ^ 2 / 2) := by
  let e := coordinateVectors (0 : Fin 2) 0
  have h : HasLaw (realField e) (gaussianReal 0 (‖e‖₊ ^ 2)) (law (Fin 2)) :=
    ⟨by unfold realField; fun_prop, realField_law e⟩
  have he (z : Sample (Fin 2)) : realField e z = z (0, 0) :=
    EuclideanSpace.basisFun_inner _ ℝ z (0, 0)
  have hn : ‖e‖₊ = 1 := by simp [e, coordinateVectors]
  simpa [mgf, he, hn] using mgf_gaussianReal h b

private theorem scalarDenom_expand (ρ : ℝ) (z : Sample (Fin 2)) :
    scalarDenom (scaledPair ρ z) = 1 + 2 * ρ / √2 * z (0, 0) +
      ρ ^ 2 * (‖coordinate 0 z‖ ^ 2 + ‖coordinate 1 z‖ ^ 2) := by
  have hre : (coordinate 0 z).re = z (0, 0) / √2 := by
    simp [coordinate_apply]
  simp only [scalarDenom, scaledPair, Complex.normSq_add, map_one, Complex.normSq_mul,
    Complex.normSq_ofReal, one_mul, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hre]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  ring

private theorem tilted_coordinate_mgf (u : ℝ≥0) (b : ℝ) :
    (∫ z, deletionComplexTiltWeight (fun _ ↦ u) z * Real.exp (b * z (0, 0)) ∂law (Fin 2)) =
      Real.exp (b ^ 2 / (2 * (1 + (u : ℝ)))) := by
  rw [deletion_complex_gaussian_tilt (fun _ : Fin 2 ↦ u)
    (fun z ↦ Real.exp (b * z (0, 0))) (by fun_prop)]
  change (∫ z, Real.exp (b * ((√(1 + (u : ℝ)))⁻¹ * z (0, 0))) ∂law (Fin 2)) = _
  simp_rw [← mul_assoc, real_coordinate_mgf]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv, div_div, mul_comm _ 2]

/-- Joint Laplace transform for the two independent complex coordinates in
`bias:eq:scalarmeaninverse`. It includes the degenerate scale ρ = 0. -/
theorem scalar_laplace (ρ t : ℝ) (ht : 0 ≤ t) :
    (∫ z, Real.exp (-(t * scalarDenom (scaledPair ρ z))) ∂law (Fin 2)) =
      (1 + t * ρ ^ 2)⁻¹ ^ 2 * Real.exp (-(t / (1 + t * ρ ^ 2))) := by
  let u : ℝ≥0 := ⟨t * ρ ^ 2, mul_nonneg ht (sq_nonneg ρ)⟩
  have hu : (u : ℝ) = t * ρ ^ 2 := rfl
  let b := -t * (2 * ρ / √2)
  have hpos : 0 < 1 + t * ρ ^ 2 := by positivity
  have hsplit (z : Sample (Fin 2)) :
      (1 + t * ρ ^ 2) ^ 2 * Real.exp (-(t * scalarDenom (scaledPair ρ z))) =
        Real.exp (-t) * (deletionComplexTiltWeight (fun _ ↦ u) z * Real.exp (b * z (0, 0))) := by
    rw [scalarDenom_expand, deletionComplexTiltWeight, Fin.prod_univ_two, mul_mul_mul_comm
      (1 + (u : ℝ)) _ (1 + (u : ℝ)), ← pow_two, ← Real.exp_add,
      mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    simp only [hu, b]
    congr 2
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hpos.ne')
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul,
    ← integral_const_mul]
  simp_rw [hsplit]
  rw [integral_const_mul, tilted_coordinate_mgf, ← Real.exp_add]
  simp only [hu, b]
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  field_simp
  ring

end PEPSProofs.BiasConstant
