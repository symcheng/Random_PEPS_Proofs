import PEPSProofs.CheckerboardWhiteGenerationFourTheorem

/-! The finite half-plane layouts for the fifth numerical white-generation
row. Larger selections up to 21 use the same bound by far-charge monotonicity. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- Subsets of a strict half-plane of king directions, in the manuscript's
bit order. -/
def whiteMidMasks : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 36, 40, 44, 48, 52, 56,
   60, 64, 65, 66, 67, 72, 80, 88, 96, 97, 104, 112, 120, 128, 129, 130,
   131, 132, 133, 134, 135, 144, 160, 161, 176, 192, 193, 194, 195, 208, 224, 225,
   240]

/-- The new projected patterns after removing the cases already bounded
by the fourth row. -/
def whiteMidNewPatterns (c : Fin 8) : List (List ℕ) :=
  ([
    [[0,1,2,3], [0,1,3,4], [0,1,4], [0,2,3], [0,2,6], [0,3,4], [0,4], [0,6], [1,2], [1,2,3], [1,3,4,5], [1,3,5], [1,4], [1,4,5], [1,5], [2,3], [2,5], [2,5,6], [3,4,5,6], [3,4,6], [3,5,6], [3,6], [4,6]],
    [[0,1,2,3], [0,1,3,4], [0,1,4], [0,2,3], [0,3,4], [0,4], [1,2], [1,2,3], [1,4], [2,3]],
    [[0,1,3], [0,2,5], [0,3], [0,5], [1,2], [1,3,4], [1,4], [2,4], [2,4,5], [3,5]],
    [[1,2]],
    [[0,1,2,3], [0,1,3,4], [0,1,4], [0,2,3], [0,3,4], [0,4], [1,2], [1,2,3], [1,4], [2,3]],
    [[0,1,3], [0,2,5], [0,3], [0,5], [1,2], [1,3,4], [1,4], [2,4], [2,4,5], [3,5]],
    [[1,2]],
    [[1,2]]] : List (List (List ℕ)))[c.val]!

private def whiteMidCoverCheck (c : Fin 8) (mask : ℕ) : Bool :=
  let visible := whiteFourVisible c mask
  whiteFourMasks.any (fun previous ↦ visible == whiteFourVisible c previous) ||
    (whiteMidNewPatterns c).any (fun indices ↦ visible == whiteFourSelection c indices)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteMid_cover_checked (c : Fin 8) :
    whiteMidMasks.all (whiteMidCoverCheck c) = true := by fin_cases c <;> decide +kernel

/-- Every projected half-plane pattern reuses the fourth row or is one of
the additional patterns needed for the fifth row. -/
theorem whiteMid_mask_cover (c : Fin 8) (mask : ℕ) (hMask : mask ∈ whiteMidMasks) :
    (∃ previous ∈ whiteFourMasks, whiteFourVisible c mask = whiteFourVisible c previous) ∨
    (∃ indices ∈ whiteMidNewPatterns c, whiteFourVisible c mask = whiteFourSelection c indices) := by
  have h := List.all_eq_true.mp (whiteMid_cover_checked c) mask hMask
  simpa only [whiteMidCoverCheck, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] using h

/-- Check up to 16 exact deletion masks with the selected sites fixed. -/
def checkedWhiteMidChunk (c : Fin 8) (indices : List ℕ) (block : Fin 2) : Bool :=
  let selected := whiteFourSelection c indices
  (List.range 16).all fun offset ↦
    let mask := 16 * block.val + offset
    if mask < 2 ^ selected.count false then
      match generationLocalPrice c 4 (whiteTriangleFlags selected mask) with
      | some cost => decide (cost ≤ 9973808608969)
      | none => false
    else true

/-- Check the selected pattern indexed within its active cut. -/
def checkedWhiteMidIndexChunk (c : Fin 8) (index : ℕ) (block : Fin 2) : Bool :=
  checkedWhiteMidChunk c (whiteMidNewPatterns c)[index]! block

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Exact witness for the fifth-row price. The full king mask has two
selected positions visible in the one-arm cut. -/
theorem whiteMid_price_witness :
    5 ∈ whiteMidMasks ∧ [0,1,1].map (· == 1) = whiteFourVisible 7 5 ∧
      generationLocalPrice 7 4 [0,1,1] = some 9973808608969 := by decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
