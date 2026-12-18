import PEPSProofs.CheckerboardNineMoments

/-! Exact rational upper bounds on the two small angular polynomials.
Evaluate the padded partitions in the kernel. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def polyCap (a : ℕ) : ℚ :=
  if a = 9 then 1062607 / 1000000 else 10307554 / 10000000

def pairCap (a : ℕ) : ℚ :=
  if a = 9 then 1282566 / 1000000 else 1167552 / 1000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem poly_checked {a : ℕ} (ha : a = 9 ∨ a = 18) : polyMoment a 18 ≤ polyCap a := by
  rcases ha with rfl | rfl
  · decide +kernel
  · decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardNine
