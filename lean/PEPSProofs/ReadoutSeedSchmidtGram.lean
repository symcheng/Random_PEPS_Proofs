import PEPSProofs.ReadoutSeedCovarianceJensen
import QICLean.Probability.ComplexGaussian.SchmidtSource

/-! The one-vertex Schmidt split of a conditional Gaussian contraction.
The remaining tensors are held fixed in the coefficient array. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I U E R A : Type*} [Fintype I] [Fintype U] [Fintype E] [Fintype R] [Fintype A]
  [DecidableEq I] [DecidableEq U] [DecidableEq E] [DecidableEq A]

def seedSchmidtContraction (ψ : E × R → ℂ) (T : I → U → R → ℂ) : Matrix I (E × U) ℂ :=
  Matrix.of fun i x ↦ ∑ r, ψ (x.1, r) * T i x.2 r

def seedSchmidtSlice (φ : R → ℂ) (T : I → U → R → ℂ) : Matrix I U ℂ :=
  Matrix.of fun i u ↦ ∑ r, φ r * T i u r

omit [Fintype I] [DecidableEq I] [DecidableEq E] in
theorem seedSchmidt_contraction_gram
    (ψ : E × R → ℂ) (T : I → U → R → ℂ)
    (w : A → ℝ) (X : Matrix E A ℂ) (Y : Matrix R A ℂ)
    (hw : ∀ a, 0 ≤ w a) (hX : Xᴴ * X = 1)
    (hψ : ∀ e r, ψ (e, r) = ∑ a, (Real.sqrt (w a) : ℂ) * X e a * Y r a) :
    seedSchmidtContraction ψ T * (seedSchmidtContraction ψ T)ᴴ =
      ∑ a, (w a : ℂ) • (seedSchmidtSlice (fun r ↦ Y r a) T *
        (seedSchmidtSlice (fun r ↦ Y r a) T)ᴴ) := by
  let C : Matrix I (A × U) ℂ := Matrix.of fun i x ↦
    (Real.sqrt (w x.1) : ℂ) * seedSchmidtSlice (fun r ↦ Y r x.1) T i x.2
  let B : Matrix (A × U) (E × U) ℂ := Xᵀ ⊗ₖ (1 : Matrix U U ℂ)
  have hX' : Xᵀ * (Xᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hX, Matrix.transpose_one]
  have hB : B * Bᴴ = 1 := by
    unfold B
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hX', one_mul, Matrix.one_kronecker_one]
  have hM : seedSchmidtContraction ψ T = C * B := by
    ext i j
    rcases j with ⟨e, u⟩
    simp only [seedSchmidtContraction, Matrix.of_apply, hψ, Matrix.mul_apply, C, B,
      Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · simp only [Matrix.one_apply_eq, mul_one, seedSchmidtSlice, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    · intro v _ hv
      simp only [Matrix.one_apply_ne hv, mul_zero]
    · simp
  have hC : C * Cᴴ = ∑ a, (w a : ℂ) • (seedSchmidtSlice (fun r ↦ Y r a) T *
      (seedSchmidtSlice (fun r ↦ Y r a) T)ᴴ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, star_mul']
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hs : (Real.sqrt (w a) : ℂ) * (Real.sqrt (w a) : ℂ) = (w a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hw a)
    rw [show star (Real.sqrt (w a) : ℂ) = (Real.sqrt (w a) : ℂ) from Complex.conj_ofReal _]
    linear_combination (seedSchmidtSlice (fun r ↦ Y r a) T i u *
      star (seedSchmidtSlice (fun r ↦ Y r a) T j u)) * hs
  rw [hM, Matrix.conjTranspose_mul, Matrix.mul_assoc C B, ← Matrix.mul_assoc B Bᴴ,
    hB, Matrix.one_mul, hC]

/-- Conditional on all other tensor values, splitting one actual boundary
leg group by Schmidt decomposition bounds the seed by Gaussian slices
over the remaining boundary vectors. -/
theorem seedSchmidt_split
    (ψ : EuclideanSpace ℂ (E × R)) (hψ : ‖ψ‖ = 1) :
    ∃ (w : Fin (min (Fintype.card E) (Fintype.card R)) → ℝ)
      (Y : Matrix R (Fin (min (Fintype.card E) (Fintype.card R))) ℂ),
      (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ (∀ a, ‖(WithLp.toLp 2 fun r ↦ Y r a :
        EuclideanSpace ℂ R)‖ = 1) ∧
      ∀ T : I → U → R → ℂ,
      (∫⁻ g, seedInverseFourth (‖(seedSchmidtContraction ψ.ofLp T).toEuclideanLin g‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℂ (E × U))) ≤
        ∑ a, ENNReal.ofReal (w a) *
          ∫⁻ g, seedInverseFourth (‖(seedSchmidtSlice (fun r ↦ Y r a) T).toEuclideanLin g‖ ^ 2)
            ∂stdGaussian (EuclideanSpace ℂ U) := by
  classical
  obtain ⟨w, X, Y, hw, hweight, hX, hY, heq⟩ :=
    QICLean.ComplexGaussian.exists_probability_schmidtSourceFrames ψ hψ
  refine ⟨w, Y, hw, hweight, ?_, ?_⟩
  · intro a
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hdiag := congrFun (congrFun hY a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    rw [← Complex.ofReal_inj]
    push_cast
    convert hdiag using 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.ofReal_pow]
    exact_mod_cast congrArg Complex.ofReal (Complex.sq_norm (Y r a)) |>.trans
      (Complex.normSq_eq_conj_mul_self (z := Y r a))
  · intro T
    apply seedGaussian_inverse_fourth_covariance_jensen _ _ _ hw hweight
    refine seedSchmidt_contraction_gram ψ.ofLp T w X Y hw hX fun e r ↦ ?_
    exact (congrFun heq (e, r)).symm

end PEPSProofs.ReadoutBorn
