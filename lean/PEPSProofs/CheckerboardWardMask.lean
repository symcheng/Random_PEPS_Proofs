import PEPSProofs.CheckerboardWardRotationBound
import PEPSProofs.FrontierActualReadout

/-! Transport the rotated signal to the original coordinates used in
Cut.observedErrorAt. Only the selected fresh virtual legs are read. -/

open Matrix ManyBody Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierTracelessBasis FrontierFive

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L)

def cbWardLegLabel (j : J → Direction 6) (l : L) : Matrix (Fin 6) (Fin 6) ℂ :=
  if h : l ∈ J then observable (j ⟨l, h⟩) else 1

open HigherWard

variable {p : ℕ}

omit [Fintype L] in
theorem cbWard_read_leg (j : J → Direction 6) (l : L) :
    cbWardLabel J p j l = cbWardLegLabel J j l ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) := by
  unfold cbWardLabel cbWardLegLabel
  split
  · rfl
  · rw [Matrix.one_kronecker_one]

theorem cbWard_read_virtual (j : J → Direction 6) :
    cbWardRead J p j =
      (rectKronecker (cbWardLegLabel J j) ⊗ₖ
        (1 : Matrix (L → Fin p) (L → Fin p) ℂ)).submatrix (cbWardRegisters L p) (cbWardRegisters L p) := by
  ext x y
  simp only [cbWardRead, rectKronecker_apply, cbWard_read_leg, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, prod_mul_distrib, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff]
  rfl

theorem cbWard_mask_split (j : J → Direction 6) :
    let β := fun _ : L ↦ Fin 6
    reindex (cutEquiv β J) (cutEquiv β J) (rectKronecker (cbWardLegLabel J j)) =
      indexedObservable j ⊗ₖ (1 : Matrix (ComplConfig β J) (ComplConfig β J) ℂ) := by
  intro β
  have he := reindex_cutEquiv_prodOp (X := β) (Y := β) (D := J) (cbWardLegLabel J j)
  have hm (i : J) : cbWardLegLabel J j i = observable (j i) := by
    rw [cbWardLegLabel, dite_eq_left i.property]
  have hc (i : {l : L // l ∉ J}) : cbWardLegLabel J j i = 1 := by
    rw [cbWardLegLabel, dite_eq_right i.property]
  simp only [hm, hc, prodOp_one] at he
  exact he

theorem cbWard_mask_trace (N : Matrix (L → Fin 6) (L → Fin 6) ℂ) (j : J → Direction 6) :
    (N * rectKronecker (cbWardLegLabel J j)).trace =
      (regionMatrix N J * indexedObservable j).trace := by
  let e := cutEquiv (fun _ : L ↦ Fin 6) J
  rw [← Matrix.trace_submatrix_equiv e.symm (N * _),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  change (N.submatrix e.symm e.symm * reindex e e (rectKronecker (cbWardLegLabel J j))).trace = _
  rw [cbWard_mask_split, ← Matrix.trace_partialTraceRight_mul]
  rfl

theorem cbWard_energy_marginal (M : Op L p) :
    cbWardEnergy J M = ∑ j : J → Direction 6,
      ‖(regionMatrix (cbWardReduced M) J * indexedObservable j).trace‖ ^ 2 := by
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cbWard_read_virtual, cbWard_pull_trace, ← Matrix.trace_partialTraceRight_mul,
    cbWard_mask_trace]
  rfl

end PEPSProofs.ReadoutBorn
