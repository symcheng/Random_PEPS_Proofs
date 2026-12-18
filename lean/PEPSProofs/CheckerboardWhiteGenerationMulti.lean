import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! Kernel checks for the two-endpoint row of the white-generation
certificate. A bit in the deletion mask specifies an outer site other
than the old white spectator. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private def pairFlags (n spectator deleted : ℕ) : List ℕ :=
  (List.range n).map fun j ↦
    if spectator = j then 1
    else if deleted.testBit (j - if spectator < j then 1 else 0) then 2 else 0

/-- Price of a generation begun with two selected white sites, one
at the center and one at the given visible outer position. -/
def generationWhitePairPrice (c : Fin 8) (spectator deleted : ℕ) : Option ℕ :=
  generationLocalPrice c 1 (pairFlags (generationOuterPositions c).length spectator deleted)

private def twoPointBound : ℕ := 5504268740474

private def pairChunk (c : Fin 8) (spectator start count : ℕ) : Bool :=
  (List.range count).all fun i ↦
    match generationWhitePairPrice c spectator (start + i) with
    | some n => decide (n ≤ twoPointBound)
    | none => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem criticalPairChunk_checked (block : Fin 4) :
    pairChunk 0 2 (16 * block.val) 16 = true := by
  fin_cases block <;> decide +kernel

/-- In the three-arm geometry with the spectator two fine edges away at
((1,-1)), all 64 outer deletion masks obey the printed two-point bound. -/
theorem threeArmWhitePair_le (deleted : ℕ) (hd : deleted < 64) :
    ∃ cost, generationWhitePairPrice 0 2 deleted = some cost ∧ cost ≤ 5504268740474 := by
  let block : Fin 4 := ⟨deleted / 16, by omega⟩
  have hMem : deleted % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (criticalPairChunk_checked block) (deleted % 16) hMem
  have hDecompose : 16 * block.val + deleted % 16 = deleted := by
    have hq := Nat.mod_add_div deleted 16
    dsimp only [block]
    omega
  change (match generationWhitePairPrice 0 2 (16 * block.val + deleted % 16) with
    | some n => decide (n ≤ twoPointBound)
    | none => false) = true at h
  rw [hDecompose] at h
  cases he : generationWhitePairPrice 0 2 deleted with
  | none => rw [he] at h; contradiction
  | some cost => rw [he] at h; exact ⟨cost, rfl, of_decide_eq_true h⟩

theorem threeArmWhitePair_spectator :
    (generationOuterPositions 0)[2]? = some (1, -1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The two-point rounded constant is attained in the checked geometry. -/
theorem threeArmWhitePair_attains :
    generationWhitePairPrice 0 2 0 = some 5504268740474 := by decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
