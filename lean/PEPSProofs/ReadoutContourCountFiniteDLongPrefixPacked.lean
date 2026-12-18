import PEPSProofs.ReadoutContourCountFiniteDLongPrefixDistance
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.Nat.Pairing

/-! Pack the set of visited lattice points into a natural-number
bitset. The pairing and the endpoint-distance bound preserve the
exact canonical contour count. -/

namespace PEPSProofs.ReadoutBorn

private def gridPointIndex : (ℤ × ℤ) ≃ ℕ :=
  (Equiv.intEquivNat.prodCongr Equiv.intEquivNat).trans Nat.pairEquiv

private def insertPoint (seen : ℕ) (p : ℤ × ℤ) : ℕ :=
  (1 <<< gridPointIndex p) ||| seen

private def visitedBits : List (ℤ × ℤ) → ℕ
  | [] => 0
  | p :: ps => insertPoint (visitedBits ps) p

private theorem visitedBits_mem (visited : List (ℤ × ℤ)) (p : ℤ × ℤ) :
    (visitedBits visited).testBit (gridPointIndex p) = true ↔ p ∈ visited := by
  induction visited with
  | nil => simp [visitedBits]
  | cons q qs ih =>
    simp only [visitedBits, insertPoint, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, gridPointIndex.injective.eq_iff, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem visitedBits_not_mem (visited : List (ℤ × ℤ)) (p : ℤ × ℤ) :
    (visitedBits visited).testBit (gridPointIndex p) = false ↔ p ∉ visited := by
  rw [← Bool.not_eq_true, visitedBits_mem]

/-- Evaluate endpoint-pruned contours with arithmetic membership tests
in place of repeated equality scans over the visited list. -/
def bitsetPrunedContourCount : ℕ → (Fin 4 × (ℤ × ℤ)) → ℕ → ℕ
  | 0, s, _ => if s.2 = (0, 1) then 1 else 0
  | k + 1, s, seen =>
    if contourDistanceToNorth s.2 ≤ k + 1 then
      ((List.finRange 3).map fun r ↦
        let next := advanceTurn s r
        if (0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2) ∧
            seen.testBit (gridPointIndex next.2) = false then
          bitsetPrunedContourCount k next (insertPoint seen next.2)
        else 0).sum
    else 0

theorem bitsetPrunedContourCount_eq (k : ℕ) (s : Fin 4 × (ℤ × ℤ)) (visited : List (ℤ × ℤ)) :
    bitsetPrunedContourCount k s (visitedBits visited) =
      distancePrunedContourCount k s visited := by
  induction k generalizing s visited with
  | zero => rfl
  | succ k ih =>
    rw [bitsetPrunedContourCount, distancePrunedContourCount]
    split
    · congr 1
      apply List.map_congr_left
      intro r _
      let next := advanceTurn s r
      let inside := 0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2
      change (if inside ∧ (visitedBits visited).testBit (gridPointIndex next.2) = false then _ else 0) =
        (if inside ∧ next.2 ∉ visited then _ else 0)
      have hBit := visitedBits_not_mem visited next.2
      by_cases ha : inside ∧ next.2 ∉ visited
      · have hb : inside ∧ (visitedBits visited).testBit (gridPointIndex next.2) = false :=
          ⟨ha.1, hBit.mpr ha.2⟩
        rw [ite_eq_left ha, ite_eq_left hb]
        exact ih (advanceTurn s r) ((advanceTurn s r).2 :: visited)
      · have hb : ¬ (inside ∧ (visitedBits visited).testBit (gridPointIndex next.2) = false) :=
          fun h ↦ ha ⟨h.1, hBit.mp h.2⟩
        rw [ite_eq_right ha, ite_eq_right hb]
    · rfl

/-- Exact coefficient of perimeter (2n+4), computed with a packed
visited set and a distance bound. -/
def bitsetPolygonCount (n : ℕ) : ℕ :=
  bitsetPrunedContourCount (2 * n + 2) (0, (1, 0)) (visitedBits [(1, 0), (0, 0)])

theorem elementaryPolygonCount_eq_bitset (n : ℕ) :
    elementaryPolygonCount n = bitsetPolygonCount n := by
  rw [bitsetPolygonCount, bitsetPrunedContourCount_eq, elementaryPolygonCount_eq_distancePruned]

end PEPSProofs.ReadoutBorn
