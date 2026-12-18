import PEPSProofs.ReadoutContourCountDualDegree

/-! Read the edges of a finite dual graph as a grid mask. Even degrees
are exactly the local parity equations used in the ray-color argument. -/

open scoped BigOperators
open ManyBody (squareLatticeGraph squareLatticeGraph_adj squareLatticeGraph_adj_right
  squareLatticeGraph_adj_up squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

def dualCornerAt (x y : ℕ) (hx : x ≤ w) (hy : y ≤ h) : DualCorner w h :=
  (⟨x, Nat.lt_succ_of_le hx⟩, ⟨y, Nat.lt_succ_of_le hy⟩)

/-- The bit of an upward edge of the dual graph, extended by zero. -/
def dualVertical (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj] (x y : ℕ) : ZMod 2 :=
  if hx : x ≤ w then
    if hy : y < h then
      if G.Adj (dualCornerAt x y hx hy.le) (dualCornerAt x (y + 1) hx (by omega)) then 1 else 0
    else 0
  else 0

/-- The bit of a rightward edge of the dual graph, extended by zero. -/
def dualHorizontal (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj] (x y : ℕ) : ZMod 2 :=
  if hx : x < w then
    if hy : y ≤ h then
      if G.Adj (dualCornerAt x y hx.le hy) (dualCornerAt (x + 1) y (by omega) hy) then 1 else 0
    else 0
  else 0

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  exact h a

private theorem dualNeighborBit_east (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (v : DualCorner w h) :
    dualNeighborBit G v 0 = dualHorizontal G v.1.val v.2.val := by
  have hv : v.2.val ≤ h := Nat.le_of_lt_succ v.2.isLt
  by_cases hs : v.1.val < w <;> simp [dualNeighborBit, dualNeighbor, dualHorizontal, hs, hv, dualCornerAt]

private theorem dualNeighborBit_north (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (v : DualCorner w h) :
    dualNeighborBit G v 2 = dualVertical G v.1.val v.2.val := by
  have hv : v.1.val ≤ w := Nat.le_of_lt_succ v.1.isLt
  by_cases hs : v.2.val < h <;> norm_num [dualNeighborBit, dualNeighbor, dualVertical, hs, hv, dualCornerAt]

private theorem dualNeighborBit_west (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (v : DualCorner w h) :
    dualNeighborBit G v 1 = if v.1.val = 0 then 0 else dualHorizontal G (v.1.val - 1) v.2.val := by
  by_cases hs : 0 < v.1.val
  · have hn : v.1.val ≠ 0 := Nat.ne_of_gt hs
    have hv : v.2.val ≤ h := Nat.le_of_lt_succ v.2.isLt
    have hW : v.1.val - 1 < w := by have := v.1.isLt; omega
    have hEq : dualCornerAt (v.1.val - 1 + 1) v.2.val (by have := v.1.isLt; omega) hv = v :=
      Prod.ext (Fin.ext (by dsimp [dualCornerAt]; omega)) rfl
    norm_num [dualNeighborBit, dualNeighbor, dualHorizontal, hs, hn, hW, hv, hEq]
    exact if_congr (G.adj_comm _ _) rfl rfl
  · have hx : v.1.val = 0 := by omega
    norm_num [dualNeighborBit, dualNeighbor, hx]

private theorem dualNeighborBit_south (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (v : DualCorner w h) :
    dualNeighborBit G v 3 = if v.2.val = 0 then 0 else dualVertical G v.1.val (v.2.val - 1) := by
  by_cases hs : 0 < v.2.val
  · have hn : v.2.val ≠ 0 := Nat.ne_of_gt hs
    have hv : v.1.val ≤ w := Nat.le_of_lt_succ v.1.isLt
    have hH : v.2.val - 1 < h := by have := v.2.isLt; omega
    have hEq : dualCornerAt v.1.val (v.2.val - 1 + 1) hv (by have := v.2.isLt; omega) = v :=
      Prod.ext rfl (Fin.ext (by dsimp [dualCornerAt]; omega))
    norm_num [dualNeighborBit, dualNeighbor, dualVertical, hs, hn, hH, hv, hEq]
    exact if_congr (G.adj_comm _ _) rfl rfl
  · have hy : v.2.val = 0 := by omega
    norm_num [dualNeighborBit, dualNeighbor, hy]

/-- Degree parity as the four incident edge-mask bits. -/
theorem dualDegree_cast_eq_masks (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (hG : G ≤ squareLatticeGraph (w + 1) (h + 1)) (v : DualCorner w h) :
    (G.degree v : ZMod 2) =
      (dualVertical G v.1.val v.2.val + (if v.2.val = 0 then 0 else dualVertical G v.1.val (v.2.val - 1))) +
        (dualHorizontal G v.1.val v.2.val + (if v.1.val = 0 then 0 else dualHorizontal G (v.1.val - 1) v.2.val)) := by
  rw [dualDegree_cast_eq_sum G hG, Fin.sum_univ_four, dualNeighborBit_east,
    dualNeighborBit_west, dualNeighborBit_north, dualNeighborBit_south]
  abel

/-- Extend a finite even subgraph by zero to the ray-parity contour model. -/
def dualContour (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (hG : G ≤ squareLatticeGraph (w + 1) (h + 1)) (hEven : ∀ v, Even (G.degree v)) :
    EvenGridContour where
  vertical := dualVertical G
  horizontal := dualHorizontal G
  balanced := by
    intro x y
    by_cases hx : x ≤ w
    · by_cases hy : y + 1 ≤ h
      · let v := dualCornerAt (w := w) (h := h) x (y + 1) hx hy
        have hDeg := dualDegree_cast_eq_masks G hG v
        rw [ZMod.natCast_eq_zero_iff_even.mpr (hEven v)] at hDeg
        have hSum : (dualVertical G x (y + 1) + dualVertical G x y) +
            (dualHorizontal G x (y + 1) + if x = 0 then 0 else dualHorizontal G (x - 1) (y + 1)) = 0 :=
          by simpa only [v, dualCornerAt, Fin.val_mk, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using hDeg.symm
        have h₀ := congrArg (fun z ↦ z + (dualHorizontal G x (y + 1) +
          if x = 0 then 0 else dualHorizontal G (x - 1) (y + 1))) hSum
        rw [add_assoc, bit_add_self, add_zero, zero_add, add_comm (dualVertical G x (y + 1))] at h₀
        exact h₀
      · have hy₀ : ¬ y < h := by omega
        have hy₁ : ¬ y + 1 < h := by omega
        simp [dualVertical, dualHorizontal, hy, hy₀, hy₁]
    · have hx₀ : ¬ x < w := by omega
      have hx₁ : ¬ x - 1 < w := by omega
      simp [dualVertical, dualHorizontal, hx, hx₀, hx₁]

end PEPSProofs.ReadoutBorn
