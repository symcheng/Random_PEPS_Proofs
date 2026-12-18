import PEPSProofs.CheckerboardWhiteGenerationMidGeometry

/-! Square symmetries preserve the half-plane mask family, including
when the local cut is read in a different orientation. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open scoped BigOperators

/-- A square symmetry reindexes the eight cyclic directions by a quarter
turn and an optional reflection. -/
def whiteMidSymmetryIndex (turns : Fin 4) (reflected : Bool) (i : Fin 8) : Fin 8 :=
  ⟨((if reflected then 8 - i.val else i.val) + 2 * turns.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Read a mask in an oriented local chart. -/
def whiteMidOrientMask (turns : Fin 4) (reflected : Bool) (mask : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i ↦ mask.testBit (whiteMidSymmetryIndex turns reflected i).val),
    2 ^ i.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteMid_orient_checked (turns : Fin 4) (reflected : Bool) :
    whiteMidMasks.all (fun m ↦ decide (whiteMidOrientMask turns reflected m ∈ whiteMidMasks)) = true := by
  fin_cases turns <;> cases reflected <;> decide +kernel

/-- The allowed half-plane masks are preserved under all square symmetries. -/
theorem whiteMid_orient_mask_mem (turns : Fin 4) (reflected : Bool) (mask : ℕ)
    (hMask : mask ∈ whiteMidMasks) :
    whiteMidOrientMask turns reflected mask ∈ whiteMidMasks :=
  of_decide_eq_true (List.all_eq_true.mp (whiteMid_orient_checked turns reflected) mask hMask)

end PEPSProofs.CheckerboardWhiteGeneration
