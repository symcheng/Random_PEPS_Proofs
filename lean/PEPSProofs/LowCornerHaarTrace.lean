import PEPSProofs.LowCornerHaarGram
import QICLean.Algebra.TensorPowerPartialTrace
import QICLean.Analysis.WeightedRectangular

/-! The permutation traces used by the low-corner Haar calculation.
Grouping four indices into pairs also exhibits the two virtual swaps
as the square of the purity probe. -/

open Matrix PermutationRepresentation TensorPower Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius
open PEPSProofs.ReadoutBorn
noncomputable section

namespace PEPSProofs.LowCorner

private abbrev cycleFour : Perm4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private theorem cycle_classes (σ : Perm4) :
    (cycleCode σ = 0 ∧ ∃ τ : Perm4, (τ⁻¹ * σ * τ) 0 = 0) ∨
    (cycleCode σ = 2 ∧ ∃ τ : Perm4, τ⁻¹ * σ * τ = cbWardAll4) ∨
    (cycleCode σ = 4 ∧ ∃ τ : Perm4, τ⁻¹ * σ * τ = cycleFour) := by
  revert σ
  decide +kernel

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

def replica (X : Matrix I I ℂ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  (tensorPow X * permOp (copyPerm I k) σ).trace

private theorem replica_conjugate (X : Matrix I I ℂ) (σ τ : Equiv.Perm (Fin k)) :
    replica X (τ⁻¹ * σ * τ) = replica X σ := by
  have hc := commute_permOp_copyPerm_tensorPow X τ
  unfold replica
  rw [map_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hc.eq, Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left]

private theorem replica_entries (X : Matrix I I ℂ) (σ : Equiv.Perm (Fin k)) :
    replica X σ = ∑ x : Fin k → I, ∏ i, X (x i) (x (σ.symm i)) := by
  simp only [replica, Matrix.trace, diag_apply, Matrix.mul_apply, permOp_apply_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte, tensorPow_apply]
  rfl

private theorem replica_fixed (X : Matrix I I ℂ) (hz : X.trace = 0)
    (σ : Perm4) (hf : σ 0 = 0) :
    replica X σ = 0 := by
  have hf' : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hf.symm
  have hs (i : Fin 3) : σ.symm i.succ ≠ 0 := by
    intro he
    have hem := σ.symm.injective (he.trans hf'.symm)
    exact Fin.succ_ne_zero _ hem
  rw [replica_entries, ← (Fin.consEquiv (fun _ : Fin (3 + 1) ↦ I)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have he (a : I) (i : Fin 3) :
      Fin.cons (α := fun _ : Fin 4 ↦ I) a y (σ.symm i.succ) = y ((σ.symm i.succ).pred (hs i)) := by
    simpa only [Fin.succ_pred] using Fin.cons_succ (α := fun _ : Fin 4 ↦ I) a y ((σ.symm i.succ).pred (hs i))
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, hf', Fin.cons_zero, Fin.cons_succ, he]
  rw [← Finset.sum_mul, show ∑ a, X a a = 0 from hz, zero_mul]

private def fourIndex (I : Type*) : (I × I) × I × I ≃ (Fin 4 → I) :=
  (((finTwoArrowEquiv I).symm).prodCongr (finTwoArrowEquiv I).symm).trans
    ((((finSumFinEquiv (m := 2) (n := 2)).symm.arrowCongr (Equiv.refl I)).trans
       (Equiv.sumArrowEquivProdArrow _ _ _)).symm)

theorem replica_double_swap (X : Matrix I I ℂ) :
    replica X cbWardAll4 = (X * X).trace ^ 2 := by
  rw [replica_entries, ← (fourIndex I).sum_comp, sq]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four, Matrix.trace, diag_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact (mul_assoc (X a b * X b a) (X c d) (X d c)).trans (mul_comm _ _)

private theorem replica_cycle_four (X : Matrix I I ℂ) :
    replica X cycleFour = (X ^ 4).trace := by
  rw [replica_entries, ← (fourIndex I).sum_comp, pow_succ, pow_succ, sq]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four, Matrix.trace, diag_apply,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  change X a d * X b a * X c b * X d c = X a d * X d c * X c b * X b a
  ring

theorem four_replica_sum {D p : ℕ} (h : Pair D p)
    (X : Matrix I I ℂ) (hz : X.trace = 0) :
    (∑ σ, fourCoeff D σ * replica X σ) =
      (bTwo D : ℂ) * (X * X).trace ^ 2 + (bFour D : ℂ) * (X ^ 4).trace := by
  rw [← (four_coeff_sums h).1, ← (four_coeff_sums h).2,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rcases cycle_classes σ with ⟨hc, τ, he⟩ | ⟨hc, τ, he⟩ | ⟨hc, τ, he⟩
  · rw [← replica_conjugate X σ τ, replica_fixed X hz _ he]
    norm_num [hc]
  · rw [← replica_conjugate X σ τ, he, replica_double_swap]
    norm_num [hc]
  · rw [← replica_conjugate X σ τ, he, replica_cycle_four]
    norm_num [hc]

theorem replica_swap (X : Matrix I I ℂ) :
    replica X cbWardPair = (X * X).trace := by
  rw [replica_entries, ← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.prod_univ_two]
  rfl

theorem trace_two (X : Matrix I I ℂ) :
    (tensorPow (k := 2) X).trace = X.trace ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPow_apply, Fin.prod_univ_two]
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type, sq,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem replica_partialTrace (X : Matrix (I × J) (I × J) ℂ)
    (σ : Equiv.Perm (Fin k)) :
    (tensorPow X * cbWardLegOperator I J σ).trace =
      replica (Matrix.partialTraceRight X) σ := by
  let e := cbWardSeparate I J k
  have hp : Matrix.partialTraceRight ((tensorPow (k := k) X).submatrix e.symm e.symm) =
      tensorPow (k := k) (Matrix.partialTraceRight X) := by
    ext i j
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, tensorPow_apply]
    exact (Fintype.prod_sum (fun (t : Fin k) (u : J) ↦ X (i t, u) (j t, u))).symm
  rw [cbWardLegOperator, ← Matrix.trace_submatrix_equiv e.symm,
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  simp only [Matrix.submatrix_submatrix, show cbWardSeparate I J k = e from rfl,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [← Matrix.trace_partialTraceRight_mul, hp, replica]

end PEPSProofs.LowCorner
