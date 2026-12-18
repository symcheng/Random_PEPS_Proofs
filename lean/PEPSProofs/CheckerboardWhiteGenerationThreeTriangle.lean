import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! Arithmetic layouts for choosing an endpoint of a white triangle.
At the chosen endpoint one visible offset is axial and the other diagonal.
The offsets lie at fine-lattice Manhattan distance two. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- The offset of the axial white site has one zero coordinate. -/
def generationWhiteAxial (p : ℤ × ℤ) : Bool := p.1 == 0 || p.2 == 0

/-- At a usable anchor, the two white neighbours have different axial types
and are fine-lattice Manhattan distance two apart. -/
def generationWhiteTriangleOffsetPair (p q : ℤ × ℤ) : Bool :=
  (generationWhiteAxial p != generationWhiteAxial q) &&
    decide (Int.natAbs (p.1 - q.1) + Int.natAbs (p.2 - q.2) = 2)

/-- Two indexed outer sites in the sector of the third-row computation. -/
def generationWhiteTriangleSector (c : Fin 8) (i j : ℕ) : Bool :=
  match (generationOuterPositions c)[i]?, (generationOuterPositions c)[j]? with
  | some p, some q => decide (i < j) && generationWhiteTriangleOffsetPair p q
  | _, _ => false

/-- Locations of the two selected visible sites, indexed in the original outer list. -/
def whiteTriangleSelection (length i j : ℕ) : List Bool :=
  (List.range length).map fun k ↦ i == k || j == k

/-- Fill the unselected positions from the deletion mask in increasing index order. -/
def whiteTriangleFlags : List Bool → ℕ → List ℕ
  | [], _ => []
  | true :: rest, mask => 1 :: whiteTriangleFlags rest mask
  | false :: rest, mask => (if mask.testBit 0 then 2 else 0) :: whiteTriangleFlags rest (mask / 2)

/-- The actual local price on one binary deletion layout in the triangle sector. -/
def generationWhiteTrianglePrice (c : Fin 8) (i j mask : ℕ) : Option ℕ :=
  generationLocalPrice c 2 (whiteTriangleFlags
    (whiteTriangleSelection (generationOuterPositions c).length i j) mask)

/-- A block of 16 deletion layouts to be evaluated by the kernel. -/
def checkedWhiteTriangleChunk (c : Fin 8) (i j : ℕ) (block : Fin 2) : Bool :=
  (List.range 16).all fun r ↦
    let mask := 16 * block.val + r
    if generationWhiteTriangleSector c i j &&
        decide (mask < 2 ^ ((generationOuterPositions c).length - 2)) then
      match generationWhiteTrianglePrice c i j mask with
      | some cost => decide (cost ≤ 5530288815632)
      | none => false
    else true

/-- Extract an evaluated layout from its verified block. -/
theorem whiteTriangle_bound_of_chunks (c : Fin 8) (i j mask : ℕ)
    (hSector : generationWhiteTriangleSector c i j = true)
    (hMask : mask < 2 ^ ((generationOuterPositions c).length - 2))
    (hChunks : ∀ block, checkedWhiteTriangleChunk c i j block = true) :
    ∃ cost, generationWhiteTrianglePrice c i j mask = some cost ∧ cost ≤ 5530288815632 := by
  have hLength : (generationOuterPositions c).length ≤ 7 := pairOuterLength_le c
  have hPower : 2 ^ ((generationOuterPositions c).length - 2) ≤ 32 := by
    change _ ≤ 2 ^ 5
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let block : Fin 2 := ⟨mask / 16, by omega⟩
  have hChecked := hChunks block
  unfold checkedWhiteTriangleChunk at hChecked
  have hr : mask % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hMaskDecomp : 16 * block.val + mask % 16 = mask := by dsimp [block]; omega
  have hCost := List.all_eq_true.mp hChecked _ hr
  rw [hMaskDecomp] at hCost
  have hGate : (generationWhiteTriangleSector c i j &&
      decide (mask < 2 ^ ((generationOuterPositions c).length - 2))) = true := by
    simp [hSector, hMask]
  rw [ite_eq_left hGate] at hCost
  cases hPrice : generationWhiteTrianglePrice c i j mask with
  | none => simp [hPrice] at hCost
  | some cost =>
    simp only [hPrice, decide_eq_true_eq] at hCost
    exact ⟨cost, rfl, hCost⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Equality in the finite third-row bound is attained in the three-arm geometry. -/
theorem whiteTriangle_attains :
    generationWhiteTriangleSector 0 0 2 = true ∧
    generationWhiteTrianglePrice 0 0 2 0 = some 5530288815632 := by decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
