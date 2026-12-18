import PEPSProofs.GaugeGroupingColumnFactorization
import QICLean.Analysis.KroneckerOperatorNorm

/-! Combine normalized horizontal bond insertions into a contraction on each interface. -/

open Matrix
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace PEPSProofs.GaugeGrouping

/-- Tensor product of the independently inserted matrices on one horizontal interface. -/
def gaugeSeamOperator {d h : ℕ} (K : Fin h → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin h → Fin d) (Fin h → Fin d) ℂ :=
  fun y x ↦ ∏ i, K i (y i) (x i)

theorem gaugeSeamOperator_identity {d h : ℕ} :
    gaugeSeamOperator (d := d) (fun _ : Fin h ↦ 1) = 1 := by
  classical
  ext y x
  unfold gaugeSeamOperator
  simp only [Matrix.one_apply, Fintype.prod_boole]
  simp only [funext_iff]
  by_cases he : ∀ i, y i = x i <;> simp [he]

/-- The tensor product of the normalized insertions remains a contraction. -/
theorem norm_gaugeSeamOperator_le_one {d h : ℕ} [NeZero d]
    (K : Fin h → Matrix (Fin d) (Fin d) ℂ) (hK : ∀ j, ‖K j‖ ≤ 1) :
    ‖gaugeSeamOperator K‖ ≤ 1 := by
  classical
  induction h with
  | zero =>
    have he : K = fun _ ↦ 1 := funext (fun j ↦ Fin.elim0 j)
    rw [he, gaugeSeamOperator_identity, norm_one]
  | succ h ih =>
    let E := Fin.insertNthEquiv (fun _ : Fin (h+1) ↦ Fin d) 0
    have he : gaugeSeamOperator K =
        Matrix.reindex E E (K 0 ⊗ₖ gaugeSeamOperator (fun j ↦ K j.succ)) := by
      ext y x
      simp only [gaugeSeamOperator, Fin.prod_univ_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, E, Fin.insertNthEquiv_zero]
      rfl
    rw [he]
    exact (Matrix.l2_opNorm_reindex_le _ _ _).trans <|
      (Matrix.l2_opNorm_kronecker_le _ _).trans <| by
        simpa only [one_mul] using mul_le_mul (hK 0) (ih (fun j ↦ K j.succ) (fun j ↦ hK j.succ))
          (norm_nonneg _) zero_le_one

/-- Precompose one transfer column by the insertion just to its west. -/
def gaugeColumnAfterSeam {d p k : ℕ}
    (A : Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ)
    (K : Fin (k+1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ :=
  A * (gaugeSeamOperator K ⊗ₖ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))

theorem gaugeColumnAfterSeam_apply {d p k : ℕ}
    (A : Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ)
    (K : Fin (k+1) → Matrix (Fin d) (Fin d) ℂ) (east : Fin (k+1) → Fin d)
    (σ : Fin (k+1) → Fin p) (west : Fin (k+1) → Fin d) (a : Fin d × Fin d) :
    gaugeColumnAfterSeam A K (east,σ) (west,a) =
      ∑ μ : Fin (k+1) → Fin d, (∏ j, K j (μ j) (west j)) * A (east,σ) (μ,a) := by
  classical
  rw [gaugeColumnAfterSeam, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, gaugeSeamOperator, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm _ _

theorem gaugeColumnAfterSeam_sub {d p k : ℕ}
    (A B : Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ) (K : Fin (k+1) → Matrix (Fin d) (Fin d) ℂ) :
    gaugeColumnAfterSeam (B-A) K = gaugeColumnAfterSeam B K - gaugeColumnAfterSeam A K :=
  Matrix.sub_mul _ _ _

theorem norm_gaugeColumnAfterSeam_le {d p k : ℕ} [NeZero d]
    (A : Matrix ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin p))
      ((Fin (k+1) → Fin d) × (Fin d × Fin d)) ℂ)
    (K : Fin (k+1) → Matrix (Fin d) (Fin d) ℂ) (hK : ∀ j, ‖K j‖ ≤ 1) :
    ‖gaugeColumnAfterSeam A K‖ ≤ ‖A‖ := by
  unfold gaugeColumnAfterSeam
  exact (Matrix.l2_opNorm_mul _ _).trans <| mul_le_of_le_one_right (norm_nonneg A)
    ((Matrix.l2_opNorm_kronecker_one_le _).trans (norm_gaugeSeamOperator_le_one K hK))

end PEPSProofs.GaugeGrouping
