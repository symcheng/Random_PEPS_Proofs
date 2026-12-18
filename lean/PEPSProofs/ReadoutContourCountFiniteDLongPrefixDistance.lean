import PEPSProofs.ReadoutContourCountFiniteDLongPrefix

/-! Exact finite polygon coefficients with endpoint-distance pruning.
A partial contour is discarded as soon as its prescribed closing
vertex is farther away than the number of remaining steps. -/

namespace PEPSProofs.ReadoutBorn

/-- Grid distance from the current point to the prescribed last vertex. -/
def contourDistanceToNorth (p : ℤ × ℤ) : ℕ :=
  p.1.natAbs + (p.2 - 1).natAbs

private theorem contourDistanceToNorth_le_after_step (p : ℤ × ℤ) (d : Fin 4) :
    contourDistanceToNorth p ≤ contourDistanceToNorth (p + step d) + 1 := by
  have hStep : (step d).1.natAbs + (step d).2.natAbs = 1 := by
    fin_cases d <;> decide +kernel
  have hx := Int.natAbs_sub_le (p.1 + (step d).1) (step d).1
  rw [add_sub_cancel_right] at hx
  have hy := Int.natAbs_sub_le (p.2 + (step d).2 - 1) (step d).2
  rw [show p.2 + (step d).2 - 1 - (step d).2 = p.2 - 1 by ring] at hy
  unfold contourDistanceToNorth
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private theorem sum_map_eq_zero {α : Type*} (xs : List α) (f : α → ℕ)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  rw [List.map_congr_left h]
  simp

private theorem prunedContourCount_zero_of_distance (k : ℕ) (s : Fin 4 × (ℤ × ℤ))
    (used : List (ℤ × ℤ)) (hFar : k < contourDistanceToNorth s.2) :
    prunedContourCount k s used = 0 := by
  induction k generalizing s used with
  | zero =>
    rw [prunedContourCount]
    split
    · rename_i hp
      rw [hp] at hFar
      simp [contourDistanceToNorth] at hFar
    · rfl
  | succ k ih =>
    rw [prunedContourCount]
    apply sum_map_eq_zero
    intro r _
    dsimp only
    split
    · apply ih
      simp only [advanceTurn]
      have hStep := contourDistanceToNorth_le_after_step s.2 (turn s.1 r)
      omega
    · rfl

/-- Evaluate the exact continuation count while pruning impossible
endpoint distances. -/
def distancePrunedContourCount : ℕ → (Fin 4 × (ℤ × ℤ)) → List (ℤ × ℤ) → ℕ
  | 0, s, _ => if s.2 = (0, 1) then 1 else 0
  | k + 1, s, used =>
    if contourDistanceToNorth s.2 ≤ k + 1 then
      ((List.finRange 3).map fun r ↦
        let next := advanceTurn s r
        if (0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2) ∧ next.2 ∉ used then
          distancePrunedContourCount k next (next.2 :: used)
        else 0).sum
    else 0

theorem distancePrunedContourCount_eq (k : ℕ) (s : Fin 4 × (ℤ × ℤ)) (used : List (ℤ × ℤ)) :
    distancePrunedContourCount k s used = prunedContourCount k s used := by
  induction k generalizing s used with
  | zero => rfl
  | succ k ih =>
    by_cases hd : contourDistanceToNorth s.2 ≤ k + 1
    · rw [distancePrunedContourCount, ite_eq_left hd, prunedContourCount]
      congr 1
      apply List.map_congr_left
      intro r _
      let next := advanceTurn s r
      let allowed := (0 < next.2.1 ∨ next.2.1 = 0 ∧ 0 ≤ next.2.2) ∧ next.2 ∉ used
      change (if allowed then distancePrunedContourCount k next (next.2 :: used) else 0) =
        (if allowed then prunedContourCount k next (next.2 :: used) else 0)
      rw [ih]
    · rw [distancePrunedContourCount, ite_eq_right hd]
      exact (prunedContourCount_zero_of_distance (k + 1) s used (by omega)).symm

theorem elementaryPolygonCount_eq_distancePruned (n : ℕ) :
    elementaryPolygonCount n =
      distancePrunedContourCount (2 * n + 2) (0, (1, 0)) [(1, 0), (0, 0)] := by
  rw [distancePrunedContourCount_eq, elementaryPolygonCount_eq_pruned]

end PEPSProofs.ReadoutBorn
