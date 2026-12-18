import PEPSProofs.CheckerboardWardDirections
import QICLean.Analysis.HermitianMatrixCone

/-! Projection onto local trace-zero matrices preserves every selected
readout, simultaneously for all choices of the three white rotations.
The projection is needed only for the fixed input and is not sampled. -/

open Matrix ManyBody SemidefiniteProgram HermitianMatrix Finset
open scoped Matrix Kronecker RealInnerProductSpace
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierTracelessBasis

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L)

open HigherWard

variable {p : ℕ}

theorem cbWard_product_zero {R : Finset L} {l : L} (hl : l ∉ R)
    (A : L → Matrix (White p) (White p) ℂ) (h : (A l).trace = 0) :
    regionMatrix (rectKronecker A) R = 0 := by
  let β := fun _ : L ↦ White p
  change Matrix.partialTraceRight
    (reindex (cutEquiv β R) (cutEquiv β R) (prodOp (X := β) (Y := β) A)) = 0
  rw [reindex_cutEquiv_prodOp, Matrix.partialTraceRight_kronecker, trace_prodOp]
  rw [Finset.prod_eq_zero (mem_univ (⟨l, hl⟩ : {v // v ∉ R})) h, zero_smul]

omit [Fintype L] in
theorem cbWard_rotated_label_zero (j : J → Direction 6) (l : L) (hl : l ∈ J)
    (u : unitaryGroup (White p) ℂ) :
    ((u : Matrix (White p) (White p) ℂ) *
       cbWardLabel J p j l * star (u : Matrix _ _ ℂ)).trace = 0 := by
  rw [Matrix.trace_mul_cycle, u.property.1, Matrix.one_mul, cbWardLabel, dite_eq_left hl,
    cbWardDirection, Matrix.trace_kronecker, observable_trace, zero_mul]

theorem cbWard_rotated_read_zero (j : J → Direction 6) (U : Rotations L p) :
    CbWardLocalZero J (cbWardSpin (star U) (cbWardRead J p j)) := by
  intro l hl
  simp only [cbWardSpin, cbWardRead, Pi.star_apply, Unitary.coe_star, star_star, Matrix.rectKronecker_mul]
  exact cbWard_product_zero (l := l) (by simp) _ (cbWard_rotated_label_zero J j l hl (U l))

theorem cbWard_spin_trace (U : Rotations L p) (A B : Op L p) :
    (cbWardSpin U A * B).trace = (A * cbWardSpin (star U) B).trace := by
  simp only [cbWardSpin, Pi.star_apply, Unitary.coe_star, star_star]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

def cbWardTracelessSpace (p : ℕ) : Submodule ℝ (HermitianMatrix (L → White p)) where
  carrier := {N | CbWardLocalZero J (toMatrix _ N)}
  zero_mem' := by
    intro l _
    rw [toMatrix_zero]
    ext
    simp [regionMatrix_apply]
  add_mem' := by
    intro N P hN hP l hl
    simp only [Pi.add_apply, toMatrix_add, regionMatrix, Matrix.submatrix_add, Matrix.partialTraceRight_add]
    exact (congrArg₂ (· + ·) (hN l hl) (hP l hl)).trans (zero_add _)
  smul_mem' := by
    intro a N hN l hl
    simp only [Pi.smul_apply, toMatrix_smul, regionMatrix, Matrix.submatrix_smul, Matrix.partialTraceRight_smul]
    exact (congrArg ((a : ℂ) • ·) (hN l hl)).trans (smul_zero _)

theorem cbWard_project_subspace {n : Type*} [Fintype n]
    (W : Submodule ℝ (HermitianMatrix n)) (x : HermitianMatrix n) :
    ∃ p ∈ W, ∀ y ∈ W, (toMatrix n x * toMatrix n y).trace =
      (toMatrix n p * toMatrix n y).trace := by
  obtain ⟨p, hp, z, hz, rfl⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (𝕜 := ℝ) (K := W) x
  refine ⟨p, hp, fun y hy ↦ ?_⟩
  rw [trace_mul_eq_ofReal_inner, trace_mul_eq_ofReal_inner, inner_add_left,
    real_inner_comm y z, hz y hy, add_zero]

theorem cbWard_project_trace {N : Op L p} (hN : N.IsHermitian) :
    ∃ M : Op L p, M.IsHermitian ∧ CbWardLocalZero J M ∧
      ∀ B : Op L p, B.IsHermitian → CbWardLocalZero J B →
        (N * B).trace = (M * B).trace := by
  let W := cbWardTracelessSpace J p
  let x := ofMatrix _ N hN
  obtain ⟨p, hp, he⟩ := cbWard_project_subspace W x
  refine ⟨toMatrix _ p, toMatrix_isHermitian _ _, hp, ?_⟩
  intro B hb hz
  have hy : ofMatrix _ B hb ∈ W := by
    change CbWardLocalZero J (toMatrix _ (ofMatrix _ B hb))
    rwa [toMatrix_ofMatrix]
  simpa only [x, toMatrix_ofMatrix] using he _ hy

/-- Simultaneous preservation for every product unitary. In particular,
choosing the projected signal does not require a measurable family. -/
theorem cbWard_project_energy {N : Op L p} (hN : N.IsHermitian) :
    ∃ M : Op L p, M.IsHermitian ∧ CbWardLocalZero J M ∧
      ∀ U : Rotations L p,
        cbWardEnergy J (cbWardSpin U N) = cbWardEnergy J (cbWardSpin U M) := by
  obtain ⟨M, hm, hz, he⟩ := cbWard_project_trace J hN
  refine ⟨M, hm, hz, fun U ↦ sum_congr rfl fun j _ ↦ ?_⟩
  rw [cbWard_spin_trace, cbWard_spin_trace,
    he _ (cbWard_spin_hermitian _ (cbWard_read_hermitian J p j)) (cbWard_rotated_read_zero J j U)]

end PEPSProofs.ReadoutBorn
