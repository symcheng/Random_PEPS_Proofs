import QICLean.ManyBody.Sites.Lattice.Square
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A discrete parity separation argument for square-lattice contours.
It avoids invoking a topological Jordan theorem for the boundary step. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- Edge indicators in the nonnegative lattice. The parity equation
at each vertex above the bottom row includes the left boundary at zero. -/
structure EvenGridContour where
  vertical : ℕ → ℕ → ZMod 2
  horizontal : ℕ → ℕ → ZMod 2
  balanced : ∀ x y, vertical x y + vertical x (y + 1) =
    horizontal x (y + 1) + if x = 0 then 0 else horizontal (x - 1) (y + 1)

namespace EvenGridContour

/-- Color a cell by the parity of selected vertical edges on its left ray. -/
def color (C : EvenGridContour) (x y : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range (x + 1), C.vertical i y

private theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  exact h a

theorem color_horizontal (C : EvenGridContour) (x y : ℕ) :
    C.color x y + C.color (x + 1) y = C.vertical (x + 1) y := by
  change C.color x y + (∑ i ∈ Finset.range ((x + 1) + 1), C.vertical i y) = _
  rw [Finset.sum_range_succ]
  change C.color x y + (C.color x y + C.vertical (x + 1) y) = _
  rw [← add_assoc, bit_add_self, zero_add]

theorem color_vertical (C : EvenGridContour) (x y : ℕ) :
    C.color x y + C.color x (y + 1) = C.horizontal x (y + 1) := by
  induction x with
  | zero => simpa [color] using C.balanced 0 y
  | succ x ih =>
    have hNext t : C.color (x + 1) t = C.color x t + C.vertical (x + 1) t := by
      unfold color
      rw [Finset.sum_range_succ]
    rw [hNext y, hNext (y + 1)]
    rw [add_add_add_comm, ih, C.balanced (x + 1) y]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [← add_assoc, add_comm (C.horizontal x (y + 1)) (C.horizontal (x + 1) (y + 1)),
      add_assoc, bit_add_self, add_zero]

private theorem bit_ne_iff_add_ne_zero (a b : ZMod 2) : a ≠ b ↔ a + b ≠ 0 := by
  have h : ∀ a b : ZMod 2, a ≠ b ↔ a + b ≠ 0 := by decide +kernel
  exact h a b

/-- The left-ray colors change across a horizontal step precisely when
its shared vertical edge is selected. -/
theorem color_horizontal_ne_iff (C : EvenGridContour) (x y : ℕ) :
    C.color x y ≠ C.color (x + 1) y ↔ C.vertical (x + 1) y ≠ 0 := by
  rw [bit_ne_iff_add_ne_zero, C.color_horizontal]

/-- The left-ray colors change across a vertical step precisely when
its shared horizontal edge is selected. -/
theorem color_vertical_ne_iff (C : EvenGridContour) (x y : ℕ) :
    C.color x y ≠ C.color x (y + 1) ↔ C.horizontal x (y + 1) ≠ 0 := by
  rw [bit_ne_iff_add_ne_zero, C.color_vertical]

end EvenGridContour

variable {V : Type*} {G : SimpleGraph V}

private theorem color_constant_of_induce_connected {P : Set V} (hP : (G.induce P).Connected)
    (color : V → ZMod 2) (hEdge : ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → color x = color y) :
    ∀ x ∈ P, ∀ y ∈ P, color x = color y := by
  have walk_eq {a b : P} (w : (G.induce P).Walk a b) : color a = color b := by
    induction w with
    | nil => rfl
    | @cons a b c e _ ih => exact (hEdge a a.property b b.property e).trans ih
  intro x hx y hy
  obtain ⟨w⟩ := hP.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact walk_eq w

/-- If both regions are connected, any nonempty cut contained in their
boundary already contains every boundary edge. This applies to the cut
defined by the ray-parity colors of a chosen square contour. -/
theorem contour_cut_eq_boundary {P : Set V} (hP : (G.induce P).Connected)
    (hPc : (G.induce Pᶜ).Connected) (color : V → ZMod 2)
    (hSub : ∀ x y, G.Adj x y → color x ≠ color y → (x ∈ P ↔ y ∉ P))
    (hNonempty : ∃ x y, G.Adj x y ∧ color x ≠ color y) :
    ∀ x y, G.Adj x y → (color x ≠ color y ↔ (x ∈ P ↔ y ∉ P)) := by
  classical
  have hInside := color_constant_of_induce_connected hP color (by
    intro x hx y hy e
    by_contra h
    exact ((hSub x y e h).mp hx) hy)
  have hOutside := color_constant_of_induce_connected hPc color (by
    intro x hx y hy e
    by_contra h
    exact hx ((hSub x y e h).mpr hy))
  obtain ⟨a, b, e, hDiff⟩ := hNonempty
  have hCross := hSub a b e hDiff
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ P, ∃ v ∉ P, color u ≠ color v := by
    by_cases ha : a ∈ P
    · exact ⟨a, ha, b, hCross.mp ha, hDiff⟩
    · exact ⟨b, by by_contra hb; exact ha (hCross.mpr hb), a, ha, hDiff.symm⟩
  intro x y e
  refine ⟨hSub x y e, fun hxy ↦ ?_⟩
  by_cases hx : x ∈ P
  · rw [hInside x hx u hu, hOutside y (hxy.mp hx) v hv]
    exact huv
  · have hy : y ∈ P := by by_contra h; exact hx (hxy.mpr h)
    rw [hOutside x hx v hv, hInside y hy u hu]
    exact huv.symm


open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)

variable {w h : ℕ}

/-- For two adjacent cells, the shared side belongs to the contour. -/
def EvenGridContour.crosses (C : EvenGridContour) (a b : SquareLatticeVertex w h) : Prop :=
  (a.2 = b.2 ∧
    ((a.1.val + 1 = b.1.val ∧ C.vertical b.1.val a.2.val ≠ 0) ∨
      (b.1.val + 1 = a.1.val ∧ C.vertical a.1.val b.2.val ≠ 0))) ∨
  (a.1 = b.1 ∧
    ((a.2.val + 1 = b.2.val ∧ C.horizontal a.1.val b.2.val ≠ 0) ∨
      (b.2.val + 1 = a.2.val ∧ C.horizontal b.1.val a.2.val ≠ 0)))

private def EvenGridContour.cellColor (C : EvenGridContour) (a : SquareLatticeVertex w h) : ZMod 2 :=
  C.color a.1.val a.2.val

theorem EvenGridContour.color_ne_iff_crosses (C : EvenGridContour)
    {a b : SquareLatticeVertex w h} (e : (squareLatticeGraph w h).Adj a b) :
    C.cellColor a ≠ C.cellColor b ↔ C.crosses a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [squareLatticeGraph_adj, squareLatticeHorizontalNeighbor, squareLatticeVerticalNeighbor] at e
  rcases e with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · have hn : ax ≠ bx := fun ha ↦ by simp [ha] at hx
    have hOpp : ¬ bx.val + 1 = ax.val := by omega
    simpa only [EvenGridContour.cellColor, EvenGridContour.crosses, hx, hn, hOpp,
      Prod.fst, Prod.snd, true_and, false_and, or_false, eq_self] using C.color_horizontal_ne_iff ax.val ay.val
  · have hn : ax ≠ bx := fun ha ↦ by simp [ha] at hx
    have hOpp : ¬ ax.val + 1 = bx.val := by omega
    rw [ne_comm]
    simpa only [EvenGridContour.cellColor, EvenGridContour.crosses, hx, hn, hOpp,
      Prod.fst, Prod.snd, true_and, false_and, or_false, false_or, eq_self] using
        C.color_horizontal_ne_iff bx.val ay.val
  · have hn : ay ≠ by' := fun ha ↦ by simp [ha] at hy
    have hOpp : ¬ by'.val + 1 = ay.val := by omega
    simpa only [EvenGridContour.cellColor, EvenGridContour.crosses, hy, hn, hOpp,
      Prod.fst, Prod.snd, true_and, false_and, or_false, false_or, eq_self] using C.color_vertical_ne_iff ax.val ay.val
  · have hn : ay ≠ by' := fun ha ↦ by simp [ha] at hy
    have hOpp : ¬ ay.val + 1 = by'.val := by omega
    rw [ne_comm]
    simpa only [EvenGridContour.cellColor, EvenGridContour.crosses, hy, hn, hOpp,
      Prod.fst, Prod.snd, true_and, false_and, or_false, false_or, eq_self] using
        C.color_vertical_ne_iff ax.val by'.val

/-- For a planar shape and its connected complement, a nonempty even
contour contained in the shared boundary is exactly that boundary. -/
theorem EvenGridContour.crosses_eq_boundary (C : EvenGridContour) {P : Set (SquareLatticeVertex w h)}
    (hP : ((squareLatticeGraph w h).induce P).Connected)
    (hPc : ((squareLatticeGraph w h).induce Pᶜ).Connected)
    (hSub : ∀ x y, (squareLatticeGraph w h).Adj x y → C.crosses x y → (x ∈ P ↔ y ∉ P))
    (hNonempty : ∃ x y, (squareLatticeGraph w h).Adj x y ∧ C.crosses x y) :
    ∀ x y, (squareLatticeGraph w h).Adj x y → (C.crosses x y ↔ (x ∈ P ↔ y ∉ P)) := by
  obtain ⟨x, y, e, hxy⟩ := hNonempty
  intro a b ea
  rw [← C.color_ne_iff_crosses ea]
  exact contour_cut_eq_boundary hP hPc C.cellColor
    (fun x y e h ↦ hSub x y e ((C.color_ne_iff_crosses e).mp h))
    ⟨x, y, e, (C.color_ne_iff_crosses e).mpr hxy⟩ a b ea

end PEPSProofs.ReadoutBorn
