import PEPSProofs.CheckerboardSevenPolygonEvaluation

/-! Named roots are checked against the exact ten-return recurrence.
These transport lemmas keep the recurrence out of the arithmetic reductions. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open Lean Meta Elab Command

def certifyClosingRoots (name : Name) (roots : Array (ℕ × ℕ)) : MetaM Unit :=
  TenReturnData.certifyClosingBatch name roots

def closingRootList : Array (ℕ × ℕ) :=
  ((Array.range 29).map fun i ↦ (2 * (8 + i) + 3, 0)) ++ #[(55, 1), (55, 2), (55, 3)]

theorem closingRootList_size : closingRootList.size = 32 := by
  decide +kernel

/-- One kernel reduction for all comparisons so that different roots can
share the values of their common subproblems. -/
def closingBatchCheck (centers strips : List ℕ) : Bool :=
  centers.length == 29 && strips.length == 4 &&
    ((List.range 29).all fun i ↦ decide
      (closingDigit (centers[i]?.getD 0) ((9 + i) * 77) ≤ closingCaps[i]?.getD 0)) &&
    strips.all closingStripChecked

theorem closingCenters_of_table {centers strips : List ℕ}
    (ht : closingBatchCheck centers strips = true)
    (he : ∀ i < 29, closingRoot (2 * (8 + i) + 3) 0 = centers[i]?.getD 0) :
    closingCentersChecked := by
  simp only [closingBatchCheck, Bool.and_eq_true] at ht
  intro i hi
  rw [he i hi]
  exact of_decide_eq_true (List.all_eq_true.mp ht.1.2 i (List.mem_range.mpr hi))

theorem closingStrips_of_table {centers strips : List ℕ}
    (ht : closingBatchCheck centers strips = true)
    (he : ∀ h : Fin 4, closingRoot 55 h = strips[h.val]?.getD 0) :
    ∀ h, closingStripChecked (closingRoot 55 h) = true := by
  simp only [closingBatchCheck, Bool.and_eq_true, beq_iff_eq] at ht
  intro h
  have hh : h.val < strips.length := by rw [ht.1.1.2]; exact h.isLt
  rw [he h, List.getElem?_eq_getElem hh, Option.getD_some]
  exact List.all_eq_true.mp ht.2 _ (List.getElem_mem hh)

/- Check both orientations of the unit square with the full batch generator. -/
run_cmd do
  liftTermElabM <| certifyClosingRoots `PEPSProofs.ReadoutBorn.ClosingSquare #[(3, 0)]

theorem closingSquare_count : closingDigit (closingRoot 3 0) 77 = 2 := by
  rw [show closingRoot 3 0 = _ from ClosingSquare.packedRoot_eq_3_0]
  decide +kernel

end PEPSProofs.ReadoutBorn
