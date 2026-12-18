import PEPSProofs.CheckerboardEightTorus
import PEPSProofs.CheckerboardNineStrips

/-! Cancellation of the checkerboard potential in each orientation. Moving the
strip by one lattice unit switches the phase, including across a torus seam. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open CheckerboardNine (oriented stripShift)
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L

def orbit (f : ReadoutEightWindow → ℤ) (w : ReadoutEightWindow) : ℤ :=
  ((List.finRange 8).map fun i ↦ f (w ∘ readoutEightWindowSymmetry i)).sum

/-- The right strip is anchored one step farther along the chosen axis. -/
def difference (P : Fin 2 → ℕ → ℤ) (c : Fin 2) (w : ReadoutEightWindow) : ℤ :=
  P (1 - c) (readoutEightWordValue (readoutEightWindowRightStrip w)) -
    P c (readoutEightWordValue (readoutEightWindowLeftStrip w))

theorem strip_color (he : 2 ∣ L) (phase : ZMod 2) (i : Fin 8) (x : TV) :
    color he phase (x + readoutEightTorusOffset (stripShift i)) = 1 - color he phase x := by
  apply opposite he phase
  fin_cases i <;> simp [stripShift, readoutEightWindowPosition, readoutEightWindowSymmetry,
    readoutEightTorusOffset, TNLean.PEPS.torusGraph_adj, TNLean.PEPS.torusHorizontalNeighbor,
    TNLean.PEPS.torusVerticalNeighbor, add_assoc]

theorem strip_balance (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV)
    (P : Fin 2 → ℕ → ℤ) (i : Fin 8) :
    (∑ x, difference P (color he phase x) (oriented S i x)) = 0 := by
  simp only [difference, CheckerboardNine.strip_shift, ← strip_color he phase i, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact Equiv.sum_comp (Equiv.addRight (readoutEightTorusOffset (L := L) (stripShift i)))
    (fun x ↦ P (color he phase x) (readoutEightWordValue (readoutEightWindowLeftStrip (oriented S i x))))

theorem orbit_eq (f : ReadoutEightWindow → ℤ) (w : ReadoutEightWindow) :
    orbit f w = ∑ i : Fin 8, f (w ∘ readoutEightWindowSymmetry i) := by
  rw [orbit, List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem total_difference (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV)
    (P : Fin 2 → ℕ → ℤ) :
    (∑ x, orbit (difference P (color he phase x)) (readoutEightTorusWord S x)) = 0 := by
  simp only [orbit_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ strip_balance he phase S P i

end PEPSProofs.ReadoutBorn.CheckerboardEight
