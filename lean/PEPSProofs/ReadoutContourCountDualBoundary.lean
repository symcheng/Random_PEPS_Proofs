import PEPSProofs.ReadoutContourCountDualMask
import PEPSProofs.ReadoutContourCountCycleParity

/-! The dual boundary of an occupied rectangle is an even grid graph.
The graph keeps exactly the sides across which the cell bits differ. -/

open scoped BigOperators
open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

private def edgeMask (C : EvenGridContour) (a b : DualCorner w h) : ZMod 2 :=
  if a.1.val = b.1.val then C.vertical (min a.1.val b.1.val) (min a.2.val b.2.val)
  else C.horizontal (min a.1.val b.1.val) (min a.2.val b.2.val)

private theorem edgeMask_swap (C : EvenGridContour) (a b : DualCorner w h) :
    edgeMask C b a = edgeMask C a b := by
  simp only [edgeMask, eq_comm, min_comm]

/-- Keep the selected edges of the finite dual grid. -/
def contourDualGraph (w h : ℕ) (C : EvenGridContour) : SimpleGraph (DualCorner w h) where
  Adj a b := (squareLatticeGraph (w + 1) (h + 1)).Adj a b ∧ edgeMask C a b ≠ 0
  symm := ⟨fun a b ⟨he, hbit⟩ ↦ ⟨he.symm, (edgeMask_swap C a b).symm ▸ hbit⟩⟩
  loopless := ⟨fun _ he ↦ (squareLatticeGraph (w + 1) (h + 1)).irrefl he.1⟩

instance (C : EvenGridContour) : DecidableRel (contourDualGraph w h C).Adj := by
  intro a b
  change Decidable ((squareLatticeGraph (w + 1) (h + 1)).Adj a b ∧ edgeMask C a b ≠ 0)
  infer_instance

theorem contourDualGraph_le (C : EvenGridContour) :
    contourDualGraph w h C ≤ squareLatticeGraph (w + 1) (h + 1) :=
  fun _ _ e ↦ e.1

private theorem mask_of_bit (b : ZMod 2) : (if b ≠ 0 then 1 else 0) = b := by
  have h : ∀ b : ZMod 2, (if b ≠ 0 then 1 else 0) = b := by decide +kernel
  exact h b

theorem dualVertical_contourDualGraph (C : EvenGridContour) {x y : ℕ} (hx : x ≤ w) (hy : y < h) :
    dualVertical (contourDualGraph w h C) x y = C.vertical x y := by
  have he : (squareLatticeGraph (w + 1) (h + 1)).Adj
      (dualCornerAt (w := w) (h := h) x y hx hy.le) (dualCornerAt x (y + 1) hx (by omega)) :=
    squareLatticeGraph_adj_up ⟨x, by omega⟩ ⟨y, by omega⟩ (show y + 1 < h + 1 by omega)
  unfold dualVertical
  rw [dite_eq_left hx, dite_eq_left hy]
  change (if _ ∧ edgeMask C (dualCornerAt (w := w) (h := h) x y hx hy.le)
    (dualCornerAt x (y + 1) hx (by omega)) ≠ 0 then 1 else 0) = _
  simp only [he, true_and]
  have hs : edgeMask C (dualCornerAt (w := w) (h := h) x y hx hy.le)
      (dualCornerAt x (y + 1) hx (by omega)) = C.vertical x y := by
    simp [edgeMask, dualCornerAt]
  rw [hs, mask_of_bit]

theorem dualHorizontal_contourDualGraph (C : EvenGridContour) {x y : ℕ} (hx : x < w) (hy : y ≤ h) :
    dualHorizontal (contourDualGraph w h C) x y = C.horizontal x y := by
  have he : (squareLatticeGraph (w + 1) (h + 1)).Adj
      (dualCornerAt (w := w) (h := h) x y hx.le hy) (dualCornerAt (x + 1) y (by omega) hy) :=
    squareLatticeGraph_adj_right ⟨x, by omega⟩ ⟨y, by omega⟩ (show x + 1 < w + 1 by omega)
  unfold dualHorizontal
  rw [dite_eq_left hx, dite_eq_left hy]
  change (if _ ∧ edgeMask C (dualCornerAt (w := w) (h := h) x y hx.le hy)
    (dualCornerAt (x + 1) y (by omega) hy) ≠ 0 then 1 else 0) = _
  simp only [he, true_and]
  have hs : edgeMask C (dualCornerAt (w := w) (h := h) x y hx.le hy)
      (dualCornerAt (x + 1) y (by omega) hy) = C.horizontal x y := by
    simp [edgeMask, dualCornerAt]
  rw [hs, mask_of_bit]

/-- Occupancy of an actual cell, extended by zero beyond the box. -/
def boxCellBit (S : Finset (SquareLatticeVertex w h)) (x y : ℕ) : ZMod 2 :=
  if hx : x < w then if hy : y < h then if (⟨x, hx⟩, ⟨y, hy⟩) ∈ S then 1 else 0 else 0 else 0

/-- The actual boundary of the selected cells. -/
def boxCellContour (S : Finset (SquareLatticeVertex w h)) : EvenGridContour :=
  contourOfCellColors (boxCellBit S)

theorem dualVertical_boxCellContour (S : Finset (SquareLatticeVertex w h)) (x y : ℕ) :
    dualVertical (contourDualGraph w h (boxCellContour S)) x y = (boxCellContour S).vertical x y := by
  by_cases hx : x ≤ w
  · by_cases hy : y < h
    · exact dualVertical_contourDualGraph _ hx hy
    · simp [dualVertical, hy, boxCellContour, contourOfCellColors, boxCellBit]
  · have hx₀ : ¬ x < w := by omega
    have hx₁ : ¬ x - 1 < w := by omega
    simp [dualVertical, hx, boxCellContour, contourOfCellColors, boxCellBit, hx₀, hx₁]

theorem dualHorizontal_boxCellContour (S : Finset (SquareLatticeVertex w h)) (x y : ℕ) :
    dualHorizontal (contourDualGraph w h (boxCellContour S)) x y = (boxCellContour S).horizontal x y := by
  by_cases hx : x < w
  · by_cases hy : y ≤ h
    · exact dualHorizontal_contourDualGraph _ hx hy
    · have hy₀ : ¬ y < h := by omega
      have hy₁ : ¬ y - 1 < h := by omega
      simp [dualHorizontal, hy, boxCellContour, contourOfCellColors, boxCellBit, hy₀, hy₁]
  · simp [dualHorizontal, hx, boxCellContour, contourOfCellColors, boxCellBit]

private theorem bottom_balanced (S : Finset (SquareLatticeVertex w h)) (x : ℕ) :
    (boxCellContour S).vertical x 0 =
      (boxCellContour S).horizontal x 0 + if x = 0 then 0 else (boxCellContour S).horizontal (x - 1) 0 := by
  simp [boxCellContour, contourOfCellColors]

private theorem bit_add_self (b : ZMod 2) : b + b = 0 := by
  have h : ∀ b : ZMod 2, b + b = 0 := by decide +kernel
  exact h b

/-- Every corner of the actual dual boundary has even degree, including
corners on the frame of the box. -/
theorem boxCellContour_even_degree (S : Finset (SquareLatticeVertex w h)) (v : DualCorner w h) :
    Even ((contourDualGraph w h (boxCellContour S)).degree v) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [dualDegree_cast_eq_masks _ (contourDualGraph_le _) v]
  simp only [dualVertical_boxCellContour, dualHorizontal_boxCellContour]
  by_cases hy : v.2.val = 0
  · rw [hy, ite_eq_left rfl, add_zero, bottom_balanced S v.1.val, bit_add_self]
  · let y := v.2.val - 1
    have hy' : y + 1 = v.2.val := by dsimp only [y]; omega
    have hB := (boxCellContour S).balanced v.1.val y
    rw [hy'] at hB
    rw [ite_eq_right hy, add_comm ((boxCellContour S).vertical v.1.val v.2.val)]
    change ((boxCellContour S).vertical v.1.val y + _) + _ = _
    rw [hB, bit_add_self]

end PEPSProofs.ReadoutBorn
