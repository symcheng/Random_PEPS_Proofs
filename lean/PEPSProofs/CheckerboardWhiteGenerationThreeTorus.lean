import PEPSProofs.CheckerboardWhiteGenerationThreeGeometry
import PEPSProofs.TorusGuardBox

/-! The choice of anchor for three white endpoints is compatible with torus seams. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private def reduceWhiteOffset (L : ℕ) (p : ℤ × ℤ) : ZMod L × ZMod L :=
  torusOffset (0 : ZMod L × ZMod L) p

private theorem reduceWhiteOffset_sub (L : ℕ) (p q : ℤ × ℤ) :
    reduceWhiteOffset L (generationWhiteOffsetSub p q) =
      reduceWhiteOffset L p - reduceWhiteOffset L q := by
  change ((0 + ((p.1 - q.1 : ℤ) : ZMod L)), (0 + ((p.2 - q.2 : ℤ) : ZMod L))) =
    ((0 + (p.1 : ZMod L)) - (0 + (q.1 : ZMod L)), (0 + (p.2 : ZMod L)) - (0 + (q.2 : ZMod L)))
  simp only [zero_add, Int.cast_sub]

private theorem reduceWhiteOffset_zero (L : ℕ) : reduceWhiteOffset L (0,0) = 0 := by
  change (0 + ((0 : ℤ) : ZMod L), 0 + ((0 : ℤ) : ZMod L)) = (0,0)
  simp

private theorem whiteKingOffset_manhattan (i : Fin 8) :
    Int.natAbs (generationWhiteKingOffset i).1 + Int.natAbs (generationWhiteKingOffset i).2 = 2 := by
  fin_cases i <;> decide +kernel

/-- The king-neighbour relation on the fine-coordinate torus is the image
of the eight short white offsets. -/
def generationWhiteTorusNear {L : ℕ} (p q : ZMod L × ZMod L) : Prop :=
  ∃ i, q - p = reduceWhiteOffset L (generationWhiteKingOffset i)

/-- An anchor with at most one visible neighbour, or two offsets in the
verified third-row local sector. -/
def generationWhiteTripleTorusAnchor {L : ℕ} (a b c : ZMod L × ZMod L) : Prop :=
  ¬ generationWhiteTorusNear a b ∨ ¬ generationWhiteTorusNear a c ∨
    ∃ p q : ℤ × ℤ, b-a = reduceWhiteOffset L p ∧ c-a = reduceWhiteOffset L q ∧
      generationWhiteTriangleOffsetPair p q = true

/-- A short king triangle lifts across the torus, so the same choice of
anchor applies to every three-endpoint selection on the paper's tori. -/
theorem whiteTriple_choose_torus_anchor {L : ℕ} (hL : 9 ≤ L) (a b c : ZMod L × ZMod L) :
    generationWhiteTripleTorusAnchor a b c ∨ generationWhiteTripleTorusAnchor b a c ∨
      generationWhiteTripleTorusAnchor c a b := by
  by_cases hab : generationWhiteTorusNear a b
  · by_cases hac : generationWhiteTorusNear a c
    · by_cases hbc : generationWhiteTorusNear b c
      · obtain ⟨i,hi⟩ := hab
        obtain ⟨j,hj⟩ := hac
        obtain ⟨k,hk⟩ := hbc
        let p := generationWhiteKingOffset i
        let q := generationWhiteKingOffset j
        let v := generationWhiteKingOffset k
        have hpq : reduceWhiteOffset L (generationWhiteOffsetSub q p) = reduceWhiteOffset L v := by
          rw [reduceWhiteOffset_sub L, ← hi, ← hj, ← hk]
          abel
        have hP := whiteKingOffset_manhattan i
        have hQ := whiteKingOffset_manhattan j
        have hV := whiteKingOffset_manhattan k
        change p.1.natAbs + p.2.natAbs = 2 at hP
        change q.1.natAbs + q.2.natAbs = 2 at hQ
        change v.1.natAbs + v.2.natAbs = 2 at hV
        have hDiffBox : inOffsetBox 4 (generationWhiteOffsetSub q p) := by
          constructor <;> simp only [generationWhiteOffsetSub, abs_le, Nat.cast_ofNat] <;> omega
        have hVBox : inOffsetBox 4 v := by
          constructor <;> simp only [abs_le, Nat.cast_ofNat] <;> omega
        have hd : generationWhiteOffsetSub q p = v :=
          torusOffset_inj_of_inBox (by omega : 2 * 4 < L) 0 hDiffBox hVBox hpq
        have he : generationWhiteOffsetSub p q = (-v.1, -v.2) := by
          apply Prod.ext
          · have hh := congrArg Prod.fst hd
            change q.1 - p.1 = v.1 at hh
            change p.1 - q.1 = -v.1
            omega
          · have hh := congrArg Prod.snd hd
            change q.2 - p.2 = v.2 at hh
            change p.2 - q.2 = -v.2
            omega
        have hMan : Int.natAbs (generationWhiteOffsetSub p q).1 +
            Int.natAbs (generationWhiteOffsetSub p q).2 = 2 := by
          rw [he]
          simpa only [Int.natAbs_neg] using whiteKingOffset_manhattan k
        rcases whiteTriangle_choose_anchor i j hMan with h | h | h
        · exact Or.inl (Or.inr (Or.inr ⟨p,q,hi,hj,h⟩))
        · refine Or.inr (Or.inl (Or.inr (Or.inr
              ⟨generationWhiteOffsetSub (0,0) p, generationWhiteOffsetSub q p, ?_, ?_, h⟩)))
          · rw [reduceWhiteOffset_sub, reduceWhiteOffset_zero, ← hi]
            abel
          · rw [hd]
            exact hk
        · refine Or.inr (Or.inr (Or.inr (Or.inr
              ⟨generationWhiteOffsetSub (0,0) q, generationWhiteOffsetSub p q, ?_, ?_, h⟩)))
          · rw [reduceWhiteOffset_sub, reduceWhiteOffset_zero, ← hj]
            abel
          · rw [reduceWhiteOffset_sub, ← hi, ← hj]
            abel
      · exact Or.inr (Or.inl (Or.inr (Or.inl hbc)))
    · exact Or.inl (Or.inr (Or.inl hac))
  · exact Or.inl (Or.inl hab)

end PEPSProofs.CheckerboardWhiteGeneration
