import PEPSProofs.ReadoutDeletionEightDimerBoundaryState
import PEPSProofs.ReadoutDeletionEightDimerCutRatio

/-! Pairing with an exterior state of product identity form is exactly
a squared Gaussian output with a unit purification on the open legs. -/

open scoped Matrix MatrixOrder Kronecker BigOperators ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

section

variable {O C L : Type*} [Fintype O] [Fintype C] [Fintype L]
  [DecidableEq O] [DecidableEq C] [DecidableEq L]

private def dimerColumnSlice (A : Matrix O (C × L) ℂ) (c : C) : Matrix O L ℂ :=
  A.submatrix id (fun l ↦ (c, l))

omit [DecidableEq O] [DecidableEq L] in
private theorem cutClosedState_pairing (A : Matrix O (C × L) ℂ) (τ : Matrix L L ℂ) :
    (((1 : Matrix C C ℂ) ⊗ₖ τ)ᵀ * (Aᴴ * A)).trace.re =
      ∑ c, (τᵀ * ((dimerColumnSlice A c)ᴴ * dimerColumnSlice A c)).trace.re := by
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kronecker_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    dimerColumnSlice, Matrix.submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ h
    simp [Matrix.one_apply_ne h]
  · simp

/-- Purify the trace-one open state, independently of all inside
entries, and evaluate the trace pairing as a sum of squares. -/
theorem exists_closedCut_purified_pairing (τ : Matrix L L ℂ) (hτ : τ.PosSemidef) (hTrace : τ.trace = 1) :
    ∃ ψ : EuclideanSpace ℂ (L × L), ‖ψ‖ = 1 ∧
      ∀ A : Matrix O (C × L) ℂ,
        (((1 : Matrix C C ℂ) ⊗ₖ τ)ᵀ * (Aᴴ * A)).trace.re =
          ∑ c : C, ∑ o : O, ∑ r : L, ‖∑ l : L, ψ (l, r) * A o (c, l)‖ ^ 2 := by
  let B := CFC.sqrt τ
  have hHerm : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian
  have hB : Bᴴ * B = τ := by
    rw [hHerm.eq]
    simpa only [B, pow_two] using CFC.sq_sqrt τ hτ.nonneg
  let ψ : EuclideanSpace ℂ (L × L) := WithLp.toLp 2 fun q ↦ B q.2 q.1
  refine ⟨ψ, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp only [ψ, Fintype.sum_prod_type]
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, hB, hTrace, Complex.one_re]
  · intro A
    rw [cutClosedState_pairing, ← hB]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← readoutProduct_trace_swap, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ψ, dimerColumnSlice,
      Matrix.submatrix_apply, id_eq]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end

end PEPSProofs.ReadoutBorn
