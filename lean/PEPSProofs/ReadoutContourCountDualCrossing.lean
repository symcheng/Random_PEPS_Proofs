import PEPSProofs.ReadoutContourCountDualBoundary

/-! Connect the corner graph on a padded box to primal cell crossings. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

theorem dualVertical_ne_zero_iff (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    {x y : ℕ} (hx : x ≤ w) (hy : y < h) :
    dualVertical G x y ≠ 0 ↔
      G.Adj (dualCornerAt x y hx hy.le) (dualCornerAt x (y + 1) hx (by omega)) := by
  by_cases e : G.Adj (dualCornerAt x y hx hy.le) (dualCornerAt x (y + 1) hx (by omega)) <;>
    simp [dualVertical, hx, hy, e]

theorem dualHorizontal_ne_zero_iff (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    {x y : ℕ} (hx : x < w) (hy : y ≤ h) :
    dualHorizontal G x y ≠ 0 ↔
      G.Adj (dualCornerAt x y hx.le hy) (dualCornerAt (x + 1) y (by omega) hy) := by
  by_cases e : G.Adj (dualCornerAt x y hx.le hy) (dualCornerAt (x + 1) y (by omega) hy) <;>
    simp [dualHorizontal, hx, hy, e]

theorem dualVertical_nonzero_mono {G T : SimpleGraph (DualCorner w h)}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) {x y : ℕ} (ht : dualVertical T x y ≠ 0) :
    dualVertical G x y ≠ 0 := by
  by_cases hx : x ≤ w
  · by_cases hy : y < h
    · exact (dualVertical_ne_zero_iff G hx hy).mpr (hT ((dualVertical_ne_zero_iff T hx hy).mp ht))
    · simp [dualVertical, hy] at ht
  · simp [dualVertical, hx] at ht

theorem dualHorizontal_nonzero_mono {G T : SimpleGraph (DualCorner w h)}
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T ≤ G) {x y : ℕ} (ht : dualHorizontal T x y ≠ 0) :
    dualHorizontal G x y ≠ 0 := by
  by_cases hx : x < w
  · by_cases hy : y ≤ h
    · exact (dualHorizontal_ne_zero_iff G hx hy).mpr (hT ((dualHorizontal_ne_zero_iff T hx hy).mp ht))
    · simp [dualHorizontal, hy] at ht
  · simp [dualHorizontal, hx] at ht

theorem contourDualGraph_nonempty (S : Finset (SquareLatticeVertex w h)) (hS : S.Nonempty) :
    ∃ a b, (contourDualGraph w h (boxCellContour S)).Adj a b := by
  obtain ⟨v, hv, hMin⟩ := Finset.exists_min_image S (fun v ↦ v.1.val) hS
  have hvx : v.1.val < w := v.1.isLt
  have hvy : v.2.val < h := v.2.isLt
  have hCell : boxCellBit S v.1.val v.2.val = 1 := by
    simp [boxCellBit, hvx, hvy, hv]
  have hBit : (boxCellContour S).vertical v.1.val v.2.val = 1 := by
    change boxCellBit S v.1.val v.2.val + (if v.1.val = 0 then 0
      else boxCellBit S (v.1.val - 1) v.2.val) = 1
    rw [hCell]
    split
    · simp
    · rename_i hx
      have hx' : v.1.val - 1 < w := by omega
      have hNo : (⟨v.1.val - 1, hx'⟩, v.2) ∉ S := fun hm ↦ by
        have e := hMin (⟨v.1.val - 1, hx'⟩, v.2) hm
        change v.1.val ≤ v.1.val - 1 at e
        omega
      simp [boxCellBit, hx', hvy, hNo]
  have hAdj := (dualVertical_ne_zero_iff (contourDualGraph w h (boxCellContour S)) hvx.le hvy).mp (by
    rw [dualVertical_boxCellContour, hBit]
    exact one_ne_zero)
  exact ⟨_, _, hAdj⟩

theorem boxCellContour_crosses_iff (S : Finset (SquareLatticeVertex w h)) {a b : SquareLatticeVertex w h}
    (e : (squareLatticeGraph w h).Adj a b) :
    (boxCellContour S).crosses a b ↔ (a ∈ S ↔ b ∉ S) := by
  rw [← (boxCellContour S).color_ne_iff_crosses e]
  change (boxCellContour S).color a.1.val a.2.val ≠ (boxCellContour S).color b.1.val b.2.val ↔ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [boxCellContour, contourOfCellColors_color, boxCellBit, a.1.isLt, a.2.isLt, b.1.isLt, b.2.isLt, ha, hb]

/-- The cells on the two sides of a horizontal dual edge witness its bit. -/
theorem crosses_up_iff (C : EvenGridContour) {x y : ℕ} (hx : x < w) (hy : y + 1 < h) :
    C.crosses ((⟨x, hx⟩, ⟨y, by omega⟩) : SquareLatticeVertex w h) (⟨x, hx⟩, ⟨y + 1, hy⟩) ↔
      C.horizontal x (y + 1) ≠ 0 := by
  simp [EvenGridContour.crosses]
  omega

/-- The cells on the two sides of a vertical dual edge witness its bit. -/
theorem crosses_right_iff (C : EvenGridContour) {x y : ℕ} (hx : x + 1 < w) (hy : y < h) :
    C.crosses ((⟨x, by omega⟩, ⟨y, hy⟩) : SquareLatticeVertex w h) (⟨x + 1, hx⟩, ⟨y, hy⟩) ↔
      C.vertical (x + 1) y ≠ 0 := by
  simp [EvenGridContour.crosses]
  omega

/-- Selected cells are separated from all four outer sides by a layer of
unoccupied cells. -/
def HasCellPadding (S : Finset (SquareLatticeVertex w h)) : Prop :=
  ∀ v ∈ S, 0 < v.1.val ∧ v.1.val + 1 < w ∧ 0 < v.2.val ∧ v.2.val + 1 < h

private theorem boxCellBit_nonzero_interior (S : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding S)
    {x y : ℕ} (hbit : boxCellBit S x y ≠ 0) :
    0 < x ∧ x + 1 < w ∧ 0 < y ∧ y + 1 < h := by
  unfold boxCellBit at hbit
  split at hbit
  · rename_i hx
    split at hbit
    · rename_i hy
      split at hbit
      · rename_i hm
        exact hPad (⟨x, hx⟩, ⟨y, hy⟩) hm
      · exact (hbit rfl).elim
    · exact (hbit rfl).elim
  · exact (hbit rfl).elim

private theorem add_ne_zero_or {a b : ZMod 2} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · exact Or.inr (fun hb ↦ h (by simp [ha, hb]))
  · exact Or.inl ha

theorem boxCellContour_vertical_interior (S : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding S)
    {x y : ℕ} (hbit : (boxCellContour S).vertical x y ≠ 0) :
    0 < x ∧ x < w ∧ y < h := by
  change boxCellBit S x y + (if x = 0 then 0 else boxCellBit S (x - 1) y) ≠ 0 at hbit
  rcases add_ne_zero_or hbit with hThis | hOther
  · obtain ⟨hx, hx', hy, hy'⟩ := boxCellBit_nonzero_interior S hPad hThis
    omega
  · split at hOther
    · exact (hOther rfl).elim
    · obtain ⟨hx, hx', hy, hy'⟩ := boxCellBit_nonzero_interior S hPad hOther
      omega

theorem boxCellContour_horizontal_interior (S : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding S)
    {x y : ℕ} (hbit : (boxCellContour S).horizontal x y ≠ 0) :
    x < w ∧ 0 < y ∧ y < h := by
  change boxCellBit S x y + (if y = 0 then 0 else boxCellBit S x (y - 1)) ≠ 0 at hbit
  rcases add_ne_zero_or hbit with hThis | hOther
  · obtain ⟨hx, hx', hy, hy'⟩ := boxCellBit_nonzero_interior S hPad hThis
    omega
  · split at hOther
    · exact (hOther rfl).elim
    · obtain ⟨hx, hx', hy, hy'⟩ := boxCellBit_nonzero_interior S hPad hOther
      omega

end PEPSProofs.ReadoutBorn
