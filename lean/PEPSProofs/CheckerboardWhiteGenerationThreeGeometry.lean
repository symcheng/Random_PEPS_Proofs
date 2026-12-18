import PEPSProofs.CheckerboardWhiteGenerationThreeTriangle

/-! The choice of anchor for three mutually neighbouring white endpoints. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- The eight white offsets with fine-lattice Manhattan distance two. -/
def generationWhiteKingOffset (i : Fin 8) : ℤ × ℤ :=
  ([(2,0),(1,1),(0,2),(-1,1),(-2,0),(-1,-1),(0,-2),(1,-1)] : List (ℤ × ℤ))[i.val]!

/-- Translate a fine-lattice offset from one endpoint to another. -/
def generationWhiteOffsetSub (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

set_option maxRecDepth 20000 in
/-- Among three white endpoints forming a king-neighbour triangle, some
endpoint sees one axial and one diagonal neighbour at mutual fine-lattice
Manhattan distance two. -/
theorem whiteTriangle_choose_anchor (i j : Fin 8) :
    let p := generationWhiteKingOffset i
    let q := generationWhiteKingOffset j
    let d := generationWhiteOffsetSub p q
    Int.natAbs d.1 + Int.natAbs d.2 = 2 →
      generationWhiteTriangleOffsetPair p q = true ∨
        generationWhiteTriangleOffsetPair (generationWhiteOffsetSub (0,0) p)
          (generationWhiteOffsetSub q p) = true ∨
        generationWhiteTriangleOffsetPair (generationWhiteOffsetSub (0,0) q) d = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem whiteKingOffset_exhaustive (p : ℤ × ℤ)
    (h : Int.natAbs p.1 + Int.natAbs p.2 = 2) : ∃ i, generationWhiteKingOffset i = p := by
  rcases p with ⟨x,y⟩
  dsimp only at h
  have hxl : -2 ≤ x := by omega
  have hxu : x ≤ 2 := by omega
  have hyl : -2 ≤ y := by omega
  have hyu : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> norm_num at h <;>
    first
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨5,rfl⟩
    | exact ⟨6,rfl⟩
    | exact ⟨7,rfl⟩

/-- Two planar white sites are king neighbours when the fine-lattice
Manhattan length of their relative displacement is two. -/
def generationWhiteNear (p q : ℤ × ℤ) : Prop :=
  let d := generationWhiteOffsetSub q p
  Int.natAbs d.1 + Int.natAbs d.2 = 2

/-- An endpoint either sees at most one of the others, or the two others
lie in the evaluated triangle sector. -/
def generationWhiteTripleAnchor (p q r : ℤ × ℤ) : Prop :=
  ¬ generationWhiteNear p q ∨ ¬ generationWhiteNear p r ∨
    generationWhiteTriangleOffsetPair (generationWhiteOffsetSub q p) (generationWhiteOffsetSub r p) = true

private theorem generationWhiteNear_symm {p q : ℤ × ℤ} :
    generationWhiteNear p q ↔ generationWhiteNear q p := by
  change Int.natAbs (q.1 - p.1) + Int.natAbs (q.2 - p.2) = 2 ↔ _
  unfold generationWhiteNear generationWhiteOffsetSub
  rw [← Int.natAbs_neg (q.1 - p.1), ← Int.natAbs_neg (q.2 - p.2), neg_sub, neg_sub]

/-- Every configuration of three white sites in the plane has an endpoint
covered by the two cases of the third-row computation. -/
theorem whiteTriple_choose_planar_anchor (a b c : ℤ × ℤ) :
    generationWhiteTripleAnchor a b c ∨ generationWhiteTripleAnchor b a c ∨
      generationWhiteTripleAnchor c a b := by
  by_cases hab : generationWhiteNear a b
  · by_cases hac : generationWhiteNear a c
    · by_cases hbc : generationWhiteNear b c
      · let p := generationWhiteOffsetSub b a
        let q := generationWhiteOffsetSub c a
        have hd : generationWhiteOffsetSub p q = generationWhiteOffsetSub b c := by
          ext <;> dsimp [generationWhiteOffsetSub, p, q] <;> omega
        have he : generationWhiteOffsetSub q p = generationWhiteOffsetSub c b := by
          ext <;> dsimp [generationWhiteOffsetSub, p, q] <;> omega
        have hpa : generationWhiteOffsetSub (0,0) p = generationWhiteOffsetSub a b := by
          ext <;> dsimp [generationWhiteOffsetSub, p] <;> omega
        have hqa : generationWhiteOffsetSub (0,0) q = generationWhiteOffsetSub a c := by
          ext <;> dsimp [generationWhiteOffsetSub, q] <;> omega
        obtain ⟨i, hi⟩ := whiteKingOffset_exhaustive p hab
        obtain ⟨j, hj⟩ := whiteKingOffset_exhaustive q hac
        have hh : Int.natAbs (generationWhiteOffsetSub p q).1 +
            Int.natAbs (generationWhiteOffsetSub p q).2 = 2 := by
          rw [hd]
          exact generationWhiteNear_symm.mp hbc
        have hAnchor := whiteTriangle_choose_anchor i j
        dsimp only at hAnchor
        rw [hi, hj, hpa, hqa, hd, he] at hAnchor
        rw [hd] at hh
        rcases hAnchor hh with h | h | h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl hbc)))
    · exact Or.inl (Or.inr (Or.inl hac))
  · exact Or.inl (Or.inl hab)

end PEPSProofs.CheckerboardWhiteGeneration
