import PEPSProofs.CheckerboardWhiteGenerationMulti

/-! Sharded kernel verification of the remaining local configurations
with two old white endpoints. The distinguished index can equal the
number of visible sites, representing an old endpoint outside the arms. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- Number of deletion masks after specifying the visible old spectator,
or specifying its absence by using the index at the end of the list. -/
def whitePairDeletionCount (c : Fin 8) (spectator : ℕ) : ℕ :=
  let n := (generationOuterPositions c).length
  if spectator < n then 2 ^ (n - 1) else 2 ^ n

private def pairPriceWithinBound : Option ℕ → Bool
  | some price => decide (price ≤ 5504268740474)
  | none => false

def checkedPairLayoutChunk (c : Fin 8) (spectator : ℕ) (block : Fin 8) : Bool :=
  (List.range 16).all fun j ↦
    let deleted := 16 * block.val + j
    if spectator ≤ (generationOuterPositions c).length ∧
        deleted < whitePairDeletionCount c spectator then
      pairPriceWithinBound (generationWhitePairPrice c spectator deleted)
    else true

theorem pairOuterLength_le (c : Fin 8) :
    (generationOuterPositions c).length ≤ 7 := by fin_cases c <;> decide +kernel

private theorem whitePairDeletionCount_le (c : Fin 8) (spectator : ℕ) :
    whitePairDeletionCount c spectator ≤ 128 := by
  have hLen := pairOuterLength_le c
  unfold whitePairDeletionCount
  simp only [show (128 : ℕ) = 2 ^ 7 by decide]
  split
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) hLen

theorem pairLayoutBound_of_chunks (c : Fin 8) (spectator deleted : ℕ)
    (hs : spectator ≤ (generationOuterPositions c).length)
    (hd : deleted < whitePairDeletionCount c spectator)
    (hChunks : ∀ block : Fin 8, checkedPairLayoutChunk c spectator block = true) :
    ∃ cost, generationWhitePairPrice c spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  have h128 := hd.trans_le (whitePairDeletionCount_le c spectator)
  let block : Fin 8 := ⟨deleted / 16, by omega⟩
  have hMem : deleted % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (hChunks block) (deleted % 16) hMem
  have hDecompose : 16 * block.val + deleted % 16 = deleted := by
    have hq := Nat.mod_add_div deleted 16
    dsimp only [block]
    omega
  change (if spectator ≤ (generationOuterPositions c).length ∧
        16 * block.val + deleted % 16 < whitePairDeletionCount c spectator then
      pairPriceWithinBound (generationWhitePairPrice c spectator (16 * block.val + deleted % 16))
    else true) = true at h
  rw [hDecompose, ite_eq_left ⟨hs, hd⟩] at h
  cases hp : generationWhitePairPrice c spectator deleted with
  | none => rw [hp] at h; contradiction
  | some cost => rw [hp] at h; exact ⟨cost, rfl, of_decide_eq_true h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pairOneArmChunks_checked (c : Fin 8) (h : c = 3 ∨ c = 6 ∨ c = 7)
    (spectator block : Fin 8) : checkedPairLayoutChunk c spectator.val block = true := by
  rcases h with rfl | rfl | rfl <;> fin_cases spectator <;> fin_cases block <;> decide +kernel

/-- The printed two-point bound holds in all three one-arm geometries.
It covers every visible spectator, an invisible spectator, and all
deletion masks in each case. -/
theorem whitePair_oneArm_layouts_le (c : Fin 8) (h : c = 3 ∨ c = 6 ∨ c = 7)
    (spectator deleted : ℕ) (hs : spectator ≤ (generationOuterPositions c).length)
    (hd : deleted < whitePairDeletionCount c spectator) :
    ∃ cost, generationWhitePairPrice c spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  have hs8 := hs.trans (pairOuterLength_le c)
  exact pairLayoutBound_of_chunks c spectator deleted hs hd
    (fun block ↦ pairOneArmChunks_checked c h ⟨spectator, by omega⟩ block)

end PEPSProofs.CheckerboardWhiteGeneration
