import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPacked

/-! Partition the exact packed count by the first two relative turns so
the kernel can check each smaller tree separately. -/

namespace PEPSProofs.ReadoutBorn

private def pointIndex : (ℤ × ℤ) ≃ ℕ :=
  (Equiv.intEquivNat.prodCongr Equiv.intEquivNat).trans Nat.pairEquiv

private def markPoint (seen : ℕ) (p : ℤ × ℤ) : ℕ :=
  (1 <<< pointIndex p) ||| seen

private def countWithTurns : ℕ → (Fin 4 × (ℤ × ℤ)) → ℕ → List (Fin 3) → ℕ
  | k, s, seen, [] => bitsetPrunedContourCount k s seen
  | 0, _, _, _ :: _ => 0
  | k + 1, s, seen, turn :: turns =>
    if contourDistanceToNorth s.2 ≤ k + 1 then
      let next := advanceTurn s turn
      if (0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2) ∧
          seen.testBit (pointIndex next.2) = false then
        countWithTurns k next (markPoint seen next.2) turns
      else 0
    else 0

private theorem bitsetCount_two_turns (k : ℕ) (s : Fin 4 × (ℤ × ℤ)) (seen : ℕ) :
    bitsetPrunedContourCount (k + 2) s seen =
      ((List.finRange 3).map fun a => ((List.finRange 3).map fun b =>
        countWithTurns (k + 2) s seen [a, b]).sum).sum := by
  conv_lhs => rw [bitsetPrunedContourCount]
  by_cases hStart : contourDistanceToNorth s.2 ≤ k + 2
  · rw [ite_eq_left hStart]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    let next := advanceTurn s a
    let legal := (0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2) ∧
      seen.testBit (pointIndex next.2) = false
    have hUnfold : ∀ b, countWithTurns (k + 2) s seen [a, b] =
        if legal then countWithTurns (k + 1) next (markPoint seen next.2) [b] else 0 := by
      intro b
      rw [countWithTurns, ite_eq_left hStart]
    change (if legal then bitsetPrunedContourCount (k + 1) next (markPoint seen next.2) else 0) = _
    by_cases hLegal : legal
    · simp only [hUnfold, ite_eq_left hLegal]
      conv_lhs => rw [bitsetPrunedContourCount]
      by_cases hDistance : contourDistanceToNorth next.2 ≤ k + 1
      · simp only [ite_eq_left hDistance, countWithTurns]
        rfl
      · simp [hDistance, countWithTurns]
    · simp [hUnfold, hLegal]
  · simp [hStart, countWithTurns]

/-- The count restricted to the specified two turns after the fixed east edge. -/
def bitsetPolygonTwoTurnCount (n : ℕ) (a b : Fin 3) : ℕ :=
  countWithTurns (2 * n + 2) (0, (1, 0)) (markPoint (markPoint 0 (0, 0)) (1, 0)) [a, b]

/-- The nine prefix cases recover the exact canonical polygon count. -/
theorem elementaryPolygonCount_eq_two_turns (n : ℕ) :
    elementaryPolygonCount n = ((List.finRange 3).map fun a =>
      ((List.finRange 3).map fun b => bitsetPolygonTwoTurnCount n a b).sum).sum := by
  rw [elementaryPolygonCount_eq_bitset]
  exact bitsetCount_two_turns (2 * n) (0, (1, 0)) (markPoint (markPoint 0 (0, 0)) (1, 0))

end PEPSProofs.ReadoutBorn
