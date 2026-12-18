import QICLean.Analysis.KroneckerOperatorNorm
import QICLean.Algebra.L2OpNormReindex
import Mathlib.Data.Fin.Tuple.Basic

/-! Multiply successive column operators while retaining all physical output registers. -/

open Matrix
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

private def finSnocEquiv (A : Type*) (n : ℕ) : (Fin (n+1) → A) ≃ (Fin n → A) × A where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  invFun q := Fin.lastCases q.2 q.1
  left_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv q := by
    apply Prod.ext
    · funext i
      change Fin.lastCases q.2 q.1 i.castSucc = q.1 i
      exact Fin.lastCases_castSucc i
    · change Fin.lastCases q.2 q.1 (Fin.last n) = q.2
      exact Fin.lastCases_last

private def appendColumnOutput (H P : Type*) (n : ℕ) :
    H × (Fin (n+1) → P) ≃ (H × P) × (Fin n → P) :=
  ((Equiv.refl H).prodCongr (finSnocEquiv P n)).trans
    (((Equiv.refl H).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

private def appendColumnInput (H V : Type*) (n : ℕ) :
    H × (Fin (n+1) → V) ≃ (H × (Fin n → V)) × V :=
  ((Equiv.refl H).prodCongr (finSnocEquiv V n)).trans (Equiv.prodAssoc _ _ _).symm

private def appendColumnMiddle (H V P : Type*) (n : ℕ) :
    (H × (Fin n → P)) × V ≃ (H × V) × (Fin n → P) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl H).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

variable {H V P : Type*} [Fintype H] [Fintype V] [Fintype P] [DecidableEq H] [DecidableEq V] [DecidableEq P]

/-- Apply one new column with identity on the old physical registers, after the
previous columns acted with identity on the new vertical input. -/
def appendGaugeColumn {n : ℕ}
    (T : Matrix (H × (Fin n → P)) (H × (Fin n → V)) ℂ)
    (A : Matrix (H × P) (H × V) ℂ) :
    Matrix (H × (Fin (n+1) → P)) (H × (Fin (n+1) → V)) ℂ :=
  Matrix.reindex (appendColumnOutput H P n).symm (appendColumnMiddle H V P n).symm
      (A ⊗ₖ (1 : Matrix (Fin n → P) (Fin n → P) ℂ)) *
    Matrix.reindex (Equiv.refl _) (appendColumnInput H V n).symm
      (T ⊗ₖ (1 : Matrix V V ℂ))

omit [DecidableEq H] in
/-- The only remaining sum after appending a column is the common horizontal interface. -/
theorem appendGaugeColumn_apply {n : ℕ}
    (T : Matrix (H × (Fin n → P)) (H × (Fin n → V)) ℂ)
    (A : Matrix (H × P) (H × V) ℂ)
    (o : H × (Fin (n+1) → P)) (i : H × (Fin (n+1) → V)) :
    appendGaugeColumn T A o i =
      ∑ h : H, A (o.1,o.2 (Fin.last n)) (h,i.2 (Fin.last n)) *
        T (h,fun j ↦ o.2 j.castSucc) (i.1,fun j ↦ i.2 j.castSucc) := by
  classical
  unfold appendGaugeColumn
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  let lastP := o.2 (Fin.last n)
  let initP : Fin n → P := fun j ↦ o.2 j.castSucc
  let lastV := i.2 (Fin.last n)
  let initV : Fin n → V := fun j ↦ i.2 j.castSucc
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, Equiv.refl_symm, Equiv.refl_apply]
  change (∑ pre : Fin n → P, ∑ v : V, A (o.1,lastP) (h,v) *
      (1 : Matrix (Fin n → P) (Fin n → P) ℂ) initP pre *
      (T (h,pre) (i.1,initV) * (1 : Matrix V V ℂ) v lastV)) = _
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- Retaining arbitrary spectator registers does not increase the operator norm. -/
theorem norm_appendGaugeColumn_le {n : ℕ}
    (T : Matrix (H × (Fin n → P)) (H × (Fin n → V)) ℂ)
    (A : Matrix (H × P) (H × V) ℂ) :
    ‖appendGaugeColumn T A‖ ≤ ‖A‖ * ‖T‖ := by
  unfold appendGaugeColumn
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul
      ((Matrix.l2_opNorm_reindex_le _ _ _).trans (Matrix.l2_opNorm_kronecker_one_le A))
      ((Matrix.l2_opNorm_reindex_le _ _ _).trans (Matrix.l2_opNorm_kronecker_one_le T))
      (norm_nonneg _) (norm_nonneg _))


/-- Ordered composition on the horizontal register, retaining the physical
output and the as-yet unused vertical input at each step. -/
def gaugeColumnSweep : (n : ℕ) → (Fin n → Matrix (H × P) (H × V) ℂ) →
    Matrix (H × (Fin n → P)) (H × (Fin n → V)) ℂ
  | 0, _ => Matrix.reindex (Equiv.prodUnique H (Fin 0 → P)).symm
      (Equiv.prodUnique H (Fin 0 → V)).symm (1 : Matrix H H ℂ)
  | n+1, A => appendGaugeColumn (gaugeColumnSweep n (fun j ↦ A j.castSucc)) (A (Fin.last n))

omit [DecidableEq H] in
theorem appendGaugeColumn_difference {n : ℕ}
    (T U : Matrix (H × (Fin n → P)) (H × (Fin n → V)) ℂ)
    (A B : Matrix (H × P) (H × V) ℂ) :
    appendGaugeColumn U B - appendGaugeColumn T A =
      appendGaugeColumn U (B - A) + appendGaugeColumn (U - T) A := by
  ext o i
  simp only [Matrix.add_apply, Matrix.sub_apply, appendGaugeColumn_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PEPSProofs.GaugeGrouping
