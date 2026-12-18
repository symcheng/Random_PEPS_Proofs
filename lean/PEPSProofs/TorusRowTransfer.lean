import TNLean.PEPS.TorusOperatorString
import TNLean.MPS.Core.CyclicTrace

/-! The exact periodic row contraction used by the whole-torus branch of
`thm:A`. Each row is a transfer matrix on vertical bond configurations. -/

open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)
open scoped Matrix BigOperators

namespace PEPSProofs

variable {W H : ℕ} [NeZero W] [NeZero H]
variable {K : Type*} [Fintype K] [DecidableEq K]

abbrev TorusSlice (W : ℕ) (K : Type*) := ZMod W → K

/-- Exact contraction of the horizontal bonds in one row, with its
lower and upper vertical configurations held fixed. -/
noncomputable def periodicTorusRowEntry
    (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (row : ZMod H) (input output : TorusSlice W K) : ℂ :=
  ∑ horizontal : TorusSlice W K, ∏ col : ZMod W,
    a (col, row) (output col, horizontal col, input col, horizontal (col - 1))

private def horizontalSlices :
    (ZMod H → TorusSlice W K) ≃ (TorusVertex W H → K) where
  toFun g xy := g xy.2 xy.1
  invFun f y x := f (x, y)
  left_inv _ := rfl
  right_inv _ := rfl

private def verticalSlices :
    (ZMod H → TorusSlice W K) ≃ (TorusVertex W H → K) where
  toFun g xy := g (xy.2 + 1) xy.1
  invFun f y x := f (x, y - 1)
  left_inv _ := by funext i j; simp
  right_inv _ := by funext xy; simp

/-- Regroup the native torus sum into independent horizontal contractions
per row and the remaining cyclic sum of vertical configurations. -/
theorem torusBondNetwork_eq_cyclic_rows (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    torusBondNetwork a 1 1 =
      ∑ g : ZMod H → TorusSlice W K, ∏ row : ZMod H,
        periodicTorusRowEntry a row (g row) (g (row + 1)) := by
  rw [torusBondNetwork_one, Finset.sum_comm, ← (verticalSlices (W := W) (H := H) (K := K)).sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← (horizontalSlices (W := W) (H := H) (K := K)).sum_comp]
  simp only [Fintype.prod_prod_type_right, horizontalSlices, verticalSlices, Equiv.coe_fn_mk,
    sub_add_cancel]
  simp only [periodicTorusRowEntry, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The matrix for each row, using TNLean's MPS bond alphabet `Fin (card slice)`. -/
noncomputable def periodicTorusRowMatrix (a : TorusVertex W H → (K × K × K × K) → ℂ)
    (row : Fin H) :
    Matrix (Fin (Fintype.card (TorusSlice W K))) (Fin (Fintype.card (TorusSlice W K))) ℂ :=
  Matrix.of fun i j ↦ periodicTorusRowEntry a (ZMod.finEquiv H row)
    ((Fintype.equivFin (TorusSlice W K)).symm i) ((Fintype.equivFin (TorusSlice W K)).symm j)

/-- Forming each transfer matrix once and multiplying the row matrices yields
the same contraction as summing over every bond configuration. -/
theorem torusBondNetwork_eq_trace_periodic_rows (a : TorusVertex W H → (K × K × K × K) → ℂ) :
    torusBondNetwork a 1 1 = Matrix.trace (List.ofFn (periodicTorusRowMatrix a)).prod := by
  let m : MPSTensor H (Fintype.card (TorusSlice W K)) := periodicTorusRowMatrix a
  have h := MPSTensor.trace_evalWord_eq_sum_cyclic m id
  rw [MPSTensor.evalWord_ofFn_eq_prod] at h
  change Matrix.trace (List.ofFn (periodicTorusRowMatrix a)).prod =
    ∑ g : Fin H → Fin (Fintype.card (TorusSlice W K)),
      ∏ i : Fin H, m i (g i) (g (i + 1)) at h
  rw [h, torusBondNetwork_eq_cyclic_rows]
  let e := (ZMod.finEquiv H).toEquiv
  let d := Fintype.equivFin (TorusSlice W K)
  let configs := e.arrowCongr d.symm
  rw [← configs.sum_comp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro r _
  simp [configs, periodicTorusRowMatrix, e, d, m]

end PEPSProofs
