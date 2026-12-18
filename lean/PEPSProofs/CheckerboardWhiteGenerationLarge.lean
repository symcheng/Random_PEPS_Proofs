import PEPSProofs.CheckerboardWhiteGenerationPairLayouts
import Mathlib.Data.Nat.Digits.Lemmas

/-! The finite local bound for the large white-generation row, with exact
radix encodings of the available outer states. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- The local price of the radix-encoded outer flag word at 22 white endpoints. -/
def generationLargeRadixPrice (c : Fin 8) (radix mask : ℕ) : Option ℕ :=
  generationLocalPrice c 21 (Nat.digitsAppend radix (generationOuterPositions c).length mask)

/-- A fixed-size block of valid radix-encoded local layouts. -/
def checkedLargeRadixChunk (c : Fin 8) (radix block : ℕ) : Bool :=
  (List.range 16).all fun i ↦
    let mask := 16 * block + i
    if mask < radix ^ (generationOuterPositions c).length then
      match generationLargeRadixPrice c radix mask with
      | none => false
      | some cost => decide (cost ≤ 9684626851690)
    else true

/-- Extract one finite-state price bound from its checked block, and
then use the decreasing far charge for every larger number of endpoints. -/
theorem whiteLarge_price_le_of_chunks (c : Fin 8) (radix : ℕ) (flags : List ℕ)
    (hRadix : 1 < radix) (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f < radix) {m : ℕ} (hm : 22 ≤ m)
    (hChunks : ∀ block, 16 * block < radix ^ (generationOuterPositions c).length →
      checkedLargeRadixChunk c radix block = true) :
    ∃ cost, generationLocalPrice c (m-1) flags = some cost ∧ cost ≤ 9684626851690 := by
  let mask := Nat.ofDigits radix flags
  have hMask := Nat.mapsTo_ofDigits hRadix (generationOuterPositions c).length ⟨hLen,hFlags⟩
  change mask < radix ^ (generationOuterPositions c).length at hMask
  have hBlock : 16 * (mask / 16) < radix ^ (generationOuterPositions c).length := by omega
  have hWord := (Nat.setInvOn_digitsAppend_ofDigits hRadix (generationOuterPositions c).length).1
    (show flags ∈ {L : List ℕ | L.length = (generationOuterPositions c).length ∧ ∀ f ∈ L, f < radix}
      from ⟨hLen,hFlags⟩)
  have hHave := List.all_eq_true.mp (hChunks (mask / 16) hBlock) (mask % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (if 16 * (mask / 16) + mask % 16 < radix ^ (generationOuterPositions c).length then
      match generationLargeRadixPrice c radix (16 * (mask / 16) + mask % 16) with
      | none => false
      | some cost => decide (cost ≤ 9684626851690)
      else true) = true at hHave
  have hDecompose : 16 * (mask / 16) + mask % 16 = mask := by omega
  rw [hDecompose, ite_eq_left hMask] at hHave
  unfold generationLargeRadixPrice at hHave
  rw [show Nat.digitsAppend radix (generationOuterPositions c).length mask = flags from hWord] at hHave
  cases hPrice : generationLocalPrice c 21 flags with
  | none => rw [hPrice] at hHave; contradiction
  | some price =>
    rw [hPrice] at hHave
    obtain ⟨cost, hCost, hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := m - 1) (by decide) (by omega) hPrice
    exact ⟨cost, hCost, hMono.trans (of_decide_eq_true hHave)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The reported last-row value is attained by an undeleted three-arm layout. -/
theorem whiteLarge_attains :
    generationLocalPrice 0 21 [0,1,1,0,1,0,1] = some 9684626851690 := by decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
