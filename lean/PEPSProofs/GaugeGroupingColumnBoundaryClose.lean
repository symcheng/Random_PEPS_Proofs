import QICLean.Analysis.KroneckerOperatorNorm

/-! The east boundary is restored by exactly one Bell contraction. -/

open Matrix
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

variable {H I O : Type*} [Fintype H] [Fintype I] [Fintype O] [DecidableEq H] [DecidableEq I] [DecidableEq O]

private def columnEastBell : Matrix O ((H × O) × H) ℂ :=
  fun o j ↦ if j.1.1 = j.2 ∧ o = j.1.2 then 1 else 0

/-- Restore the physical PEPS matrix whose input contains the labelled east boundary. -/
def columnBoundaryClose (T : Matrix (H × O) I ℂ) : Matrix O (I × H) ℂ :=
  Matrix.of fun o i ↦ T (i.2,o) i.1

omit [Fintype H] [Fintype I] [Fintype O] [DecidableEq H] [DecidableEq I] [DecidableEq O] in
theorem columnBoundaryClose_sub (T U : Matrix (H × O) I ℂ) :
    columnBoundaryClose (T-U) = columnBoundaryClose T - columnBoundaryClose U := rfl

omit [Fintype I] [DecidableEq I] in
private theorem columnBoundaryClose_eq_bell (T : Matrix (H × O) I ℂ) :
    columnBoundaryClose T = columnEastBell * (T ⊗ₖ (1 : Matrix H H ℂ)) := by
  classical
  ext o ⟨i,east⟩
  simp only [columnBoundaryClose, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [columnEastBell, ite_and, ite_mul, zero_mul, one_mul]
  symm
  rw [Finset.sum_eq_single east]
  · simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  · intro h _ hh
    simp only [hh, ite_false, Finset.sum_const_zero]
  · simp

private theorem columnEastBell_gram :
    (columnEastBell : Matrix O ((H × O) × H) ℂ) * (columnEastBell : Matrix O ((H × O) × H) ℂ)ᴴ =
      (Fintype.card H : ℂ) • (1 : Matrix O O ℂ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, columnEastBell,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [ite_and, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul, star_one, mul_one, Finset.card_univ]
  · rw [ite_eq_right h, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hb : i = b
    · have hz : ¬ (a = c ∧ j = b) := fun he ↦ h (hb.trans he.2.symm)
      simp [hz]
    · have hz : ¬ (a = c ∧ i = b) := fun he ↦ hb he.2
      simp [hz]

/-- Restoring the east virtual boundary costs at most the norm of one unnormalized Bell vector. -/
theorem norm_columnBoundaryClose_le (T : Matrix (H × O) I ℂ) :
    ‖columnBoundaryClose T‖ ≤ Real.sqrt (Fintype.card H) * ‖T‖ := by
  have hJ : ‖(columnEastBell : Matrix O ((H × O) × H) ℂ)‖ ≤ Real.sqrt (Fintype.card H) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (columnEastBell : Matrix O ((H × O) × H) ℂ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, columnEastBell_gram] at h
    rw [pow_two, ← h, norm_smul, Complex.norm_natCast]
    by_cases ho : Nonempty O
    · let := ho
      rw [norm_one, mul_one]
    · have : IsEmpty O := not_nonempty_iff.mp ho
      rw [Subsingleton.elim (1 : Matrix O O ℂ) 0, norm_zero, mul_zero]
      positivity
  rw [columnBoundaryClose_eq_bell]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hJ (Matrix.l2_opNorm_kronecker_one_le T) (norm_nonneg _) (Real.sqrt_nonneg _))

end PEPSProofs.GaugeGrouping
