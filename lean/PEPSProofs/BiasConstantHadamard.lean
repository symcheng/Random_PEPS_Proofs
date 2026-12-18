import PEPSProofs.TorusSmall
import QICLean.Probability.HaarProjection

/-! The local Hadamard change of basis in `bias:eq:meanbackground`.
The register order is physical, top, right, bottom, left. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped Matrix Kronecker

noncomputable section

namespace PEPSProofs.BiasConstant

/-- The real Hadamard matrix, acting on complex amplitudes. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a s ↦ (Real.sqrt 2 : ℂ) / 2 * (-1) ^ (a.val * s.val)

theorem hadamard_real (a s : Fin 2) : star (hadamard a s) = hadamard a s := by
  simp [hadamard]

theorem hadamard_orthogonal (s t : Fin 2) :
    (∑ a, hadamard a s * hadamard a t) = if s = t then 1 else 0 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases s <;> fin_cases t <;>
    norm_num [hadamard, Fin.sum_univ_two] <;> ring_nf <;> rw [h] <;> norm_num

theorem hadamard_mem_unitary : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext s t : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hadamard_real, hadamard_orthogonal,
    Matrix.one_apply]

/-- The tensor product on the four ordered virtual legs of a torus site. -/
def hadamardLegs : Matrix (TorusLegs (Fin 2)) (TorusLegs (Fin 2)) ℂ :=
  hadamard ⊗ₖ (hadamard ⊗ₖ (hadamard ⊗ₖ hadamard))

theorem hadamardLegs_mem_unitary :
    hadamardLegs ∈ Matrix.unitaryGroup (TorusLegs (Fin 2)) ℂ := by
  exact Matrix.kronecker_mem_unitary hadamard_mem_unitary
    (Matrix.kronecker_mem_unitary hadamard_mem_unitary
      (Matrix.kronecker_mem_unitary hadamard_mem_unitary hadamard_mem_unitary))

theorem hadamardLegs_apply (b i : TorusLegs (Fin 2)) :
    hadamardLegs b i =
      hadamard b.1 i.1 * (hadamard b.2.1 i.2.1 *
        (hadamard b.2.2.1 i.2.2.1 * hadamard b.2.2.2 i.2.2.2)) := by
  rfl

open QICLean.HaarProjection

private def hadamardAdjoint : Matrix.unitaryGroup (Fin 2 × TorusLegs (Fin 2)) ℂ :=
  ⟨(hadamard ⊗ₖ hadamardLegs)ᴴ,
    Unitary.star_mem (Matrix.kronecker_mem_unitary hadamard_mem_unitary hadamardLegs_mem_unitary)⟩

/-- Rotate all five registers of a single complex Gaussian tensor. -/
def hadamardSample : Sample (Fin 2 × TorusLegs (Fin 2)) ≃ₗᵢ[ℝ]
    Sample (Fin 2 × TorusLegs (Fin 2)) :=
  (sampleEquiv.trans (starAction hadamardAdjoint)).trans sampleEquiv.symm

theorem hadamardSample_measurePreserving :
    MeasurePreserving hadamardSample
      (law (Fin 2 × TorusLegs (Fin 2))) (law (Fin 2 × TorusLegs (Fin 2))) := by
  exact ⟨hadamardSample.continuous.measurable, stdGaussian_map hadamardSample⟩

theorem coordinate_hadamardSample (x : Sample (Fin 2 × TorusLegs (Fin 2)))
    (a : Fin 2) (b : TorusLegs (Fin 2)) :
    coordinate (a, b) (hadamardSample x) =
      ∑ s, ∑ i, hadamard a s * hadamardLegs b i * coordinate (s, i) x := by
  have h : (fun k ↦ coordinate k (hadamardSample x)) =
      (hadamard ⊗ₖ hadamardLegs) *ᵥ (fun k ↦ coordinate k x) := by
    rw [coordinate_eq, coordinate_eq, Matrix.mulVec_smul]
    simp only [hadamardSample, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, ofLp_starAction, hadamardAdjoint,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact (congrFun h (a, b)).trans (Fintype.sum_prod_type
    (fun k : Fin 2 × TorusLegs (Fin 2) ↦ hadamard a k.1 * hadamardLegs b k.2 * coordinate k x))

theorem hadamard_sum (a : Fin 2) :
    (∑ s, hadamard a s) = if a = 0 then (Real.sqrt 2 : ℂ) else 0 := by
  fin_cases a <;> norm_num [hadamard, Fin.sum_univ_two]
  ring

theorem hadamardLegs_sum (b : TorusLegs (Fin 2)) :
    (∑ i, hadamardLegs b i) = if b = 0 then 4 else 0 := by
  simp only [Fintype.sum_prod_type, hadamardLegs_apply, ← Finset.mul_sum,
    ← Finset.sum_mul, hadamard_sum]
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2)) = 4 := by
    rw [← mul_assoc, ← sq, ← sq, h]
    norm_num
  rcases b with ⟨u, r, d, l⟩
  simp only [show (0 : TorusLegs (Fin 2)) = (0, 0, 0, 0) from rfl,
    Prod.mk.injEq, ite_mul, mul_ite, zero_mul, mul_zero, ite_and, hc]
  split_ifs <;> rfl

/-- The unnormalized all-ones tensor becomes `√32 |0,0000⟩`. -/
theorem hadamard_sum_one (a : Fin 2) (b : TorusLegs (Fin 2)) :
    (∑ s, ∑ i, hadamard a s * hadamardLegs b i) =
      if a = 0 ∧ b = 0 then (Real.sqrt 32 : ℂ) else 0 := by
  have h : (Real.sqrt 32 : ℂ) = (Real.sqrt 2 : ℂ) * 4 := by
    rw [show (32 : ℝ) = 2 * 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Complex.ofReal_mul]
    norm_num
  rw [← Finset.sum_mul_sum, hadamard_sum, hadamardLegs_sum, h]
  split_ifs <;> simp_all

/-- The normalized local tensor in `bias:eq:meanbackground`. Retaining the phase
of the noise coefficient lets this equality hold pointwise for complex means. -/
theorem hadamard_normalized {μ : ℂ} (hμ : μ ≠ 0) (σ : ℝ)
    (x : Sample (Fin 2 × TorusLegs (Fin 2))) (a : Fin 2) (b : TorusLegs (Fin 2)) :
    (∑ s, ∑ i, hadamard a s * hadamardLegs b i * (μ + (σ : ℂ) * coordinate (s, i) x)) /
        ((Real.sqrt 32 : ℂ) * μ) =
      (if a = 0 ∧ b = 0 then 1 else 0) +
        (σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ) * coordinate (a, b) (hadamardSample x) := by
  have hden : (Real.sqrt 32 : ℂ) * μ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hμ
  simp only [mul_add, mul_left_comm _ (σ : ℂ) (coordinate _ _), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, add_div]
  rw [Finset.sum_mul_sum, hadamard_sum_one, ← coordinate_hadamardSample, div_mul_eq_mul_div]
  split <;> simp [hden]

/-- The squared magnitude is the parameter `t = (32 κ²)⁻¹` in
`bias:eq:meanbackground`, including for nonreal means. -/
theorem hadamard_noise_sq (μ : ℂ) (σ : ℝ) :
    ‖(σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ)‖ ^ 2 = (32 * (‖μ‖ / σ) ^ 2)⁻¹ := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, div_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by norm_num),
    div_pow, ← mul_div_assoc, inv_div]

/-- The threshold `bias:eq:constantthreshold` gives a uniform upper bound on `t`. -/
theorem hadamard_noise_sq_le {μ : ℂ} {σ : ℝ} (hκ : 6 ≤ ‖μ‖ / σ) :
    ‖(σ : ℂ) / ((Real.sqrt 32 : ℂ) * μ)‖ ^ 2 ≤ 1 / 1152 := by
  rw [hadamard_noise_sq, one_div]
  exact inv_anti₀ (by norm_num) (by nlinarith [sq_nonneg (‖μ‖ / σ - 6)])

/-- Applying the rotation at every site preserves the full product law. -/
theorem hadamardTorusSamples_measurePreserving (L : ℕ) [NeZero L] :
    MeasurePreserving (fun (x : nativeTorusSamples L 2 2) v ↦ hadamardSample (x v))
      (nativeTorusLaw L 2 2) (nativeTorusLaw L 2 2) := by
  exact measurePreserving_pi _ _ fun _ ↦ hadamardSample_measurePreserving

end PEPSProofs.BiasConstant
