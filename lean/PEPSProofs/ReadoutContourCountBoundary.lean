import PEPSProofs.ReadoutContourCountParity

/-! The actual grid boundary is the parity difference of neighboring
cell indicators, with zero indicators outside the grid. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- Each edge carries the difference of the colors on its two sides.
A cell outside the nonnegative grid has color zero. -/
def contourOfCellColors (cell : ℕ → ℕ → ZMod 2) : EvenGridContour where
  vertical x y := cell x y + if x = 0 then 0 else cell (x - 1) y
  horizontal x y := cell x y + if y = 0 then 0 else cell x (y - 1)
  balanced := by
    intro x y
    cases x with
    | zero => simp [add_comm]
    | succ x =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      abel

/-- Ray parity recovers the original cell colors from their grid boundary. -/
theorem contourOfCellColors_color (cell : ℕ → ℕ → ZMod 2) (x y : ℕ) :
    (contourOfCellColors cell).color x y = cell x y := by
  have hBit : ∀ a : ZMod 2, a + a = 0 := by decide +kernel
  induction x with
  | zero => simp [EvenGridContour.color, contourOfCellColors]
  | succ x hx =>
    change (∑ i ∈ Finset.range ((x + 1) + 1), (contourOfCellColors cell).vertical i y) = _
    rw [Finset.sum_range_succ]
    change (contourOfCellColors cell).color x y + (contourOfCellColors cell).vertical (x + 1) y = _
    rw [hx]
    simp only [contourOfCellColors, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [add_comm (cell (x + 1) y), ← add_assoc, hBit, zero_add]

/-- Encode unweighted occupied cells by their indicators. -/
noncomputable def supportGridBoundary (S : Finset (ℕ × ℕ)) : EvenGridContour :=
  contourOfCellColors (fun x y ↦ if (x, y) ∈ S then 1 else 0)

/-- The support's occupancy agrees with the colors read from its boundary. -/
theorem supportGridBoundary_color (S : Finset (ℕ × ℕ)) (x y : ℕ) :
    (supportGridBoundary S).color x y = (if (x, y) ∈ S then 1 else 0) :=
  contourOfCellColors_color _ _ _

end PEPSProofs.ReadoutBorn
