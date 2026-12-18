import PEPSProofs.CheckerboardWhiteGenerationThreeGeometry

/-! Local cut layouts for the fourth row of the white-generation certificate. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- The eight offsets in the bit order of the manuscript's king-mask table. -/
def whiteFourKingOffset (i : Fin 8) : ℤ × ℤ :=
  generationWhiteKingOffset (![1,0,7,6,5,4,3,2] i)

/-- The rotations and reflections of the seven sufficient nonempty masks,
and the empty mask. -/
def whiteFourMasks : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 14, 16, 24, 28, 32, 34, 40, 48, 56, 64, 96, 112, 128, 129, 130, 131, 136, 160, 192, 193, 224]

/-- Project a full king mask to the outer positions of the active cut. -/
def whiteFourVisible (c : Fin 8) (mask : ℕ) : List Bool :=
  (generationOuterPositions c).map fun p ↦
    (List.finRange 8).any fun i ↦ (whiteFourKingOffset i == p) && mask.testBit i.val

/-- Build the chosen-outer-sites word from its indices. -/
def whiteFourSelection (c : Fin 8) (indices : List ℕ) : List Bool :=
  (List.range (generationOuterPositions c).length).map indices.contains

/-- The flags priced directly after reusing the one- and two-visible-site bounds. -/
def whiteFourNewPatterns (c : Fin 8) : List (List ℕ) :=
  ([
    [[0,1,2],[0,1,3],[0,3],[0,5],[1,3,4],[2,6],[3,4,5],[3,5],[4,5,6]],
    [[0,1,2],[0,1,3],[0,3],[1,3,4]],
    [[0,1,2],[0,4],[1,3],[2,5],[3,4,5]],
    [[0,1,2]],
    [[0,1,2],[0,1,3],[0,3],[1,3,4]],
    [[0,1,2],[0,4],[1,3],[2,5],[3,4,5]],
    [[0,1,2]],
    [[0,1,2]]] : List (List (List ℕ)))[c.val]!

private def whiteFourCheckCover (c : Fin 8) (mask : ℕ) : Bool :=
  let visible := whiteFourVisible c mask
  decide (visible.count true ≤ 1) ||
    (decide (visible.count true = 2) && (List.range 8).any (fun i ↦ (List.range 8).any fun j ↦
      generationWhiteTriangleSector c i j &&
        (visible == whiteTriangleSelection (generationOuterPositions c).length i j))) ||
    (whiteFourNewPatterns c).any (fun indices ↦ visible == whiteFourSelection c indices)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteFour_mask_cover_checked (c : Fin 8) :
    whiteFourMasks.all (whiteFourCheckCover c) = true := by fin_cases c <;> decide +kernel

/-- Each projected mask allows direct reuse from the third row or one
of the new layouts. -/
theorem whiteFour_mask_cover (c : Fin 8) (mask : ℕ) (hm : mask ∈ whiteFourMasks) :
    (whiteFourVisible c mask).count true ≤ 1 ∨
    ((whiteFourVisible c mask).count true = 2 ∧
      ∃ i j, generationWhiteTriangleSector c i j = true ∧
      whiteFourVisible c mask = whiteTriangleSelection (generationOuterPositions c).length i j) ∨
    ∃ indices ∈ whiteFourNewPatterns c, whiteFourVisible c mask = whiteFourSelection c indices := by
  have h := List.all_eq_true.mp (whiteFour_mask_cover_checked c) mask hm
  simp only [whiteFourCheckCover, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | ⟨hCount,i,_,j,_,hSector,hEq⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hCount,i,j,hSector,hEq⟩)
  · exact Or.inr (Or.inr h)

/-- Check up to 16 exact deletion masks while selected sites remain fixed. -/
def checkedWhiteFourChunk (c : Fin 8) (indices : List ℕ) (block : Fin 2) : Bool :=
  let selected := whiteFourSelection c indices
  (List.range 16).all fun offset ↦
    let mask := 16 * block.val + offset
    if mask < 2 ^ selected.count false then
      match generationLocalPrice c 3 (whiteTriangleFlags selected mask) with
      | some cost => decide (cost ≤ 9719839789916)
      | none => false
    else true

end PEPSProofs.CheckerboardWhiteGeneration
