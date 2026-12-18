import PEPSProofs.CheckerboardEightDimerCut
import PEPSProofs.CheckerboardNineJoint
import PEPSProofs.CheckerboardSevenSupportGeometry

/-! Use the native active cut and exactly one permitted endpoint on each torus edge.
The history may be any subset of the chosen phase. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open CheckerboardNine (mark)
open TNLean.PEPS (TorusVertex torusGraph)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def permitted (he : 2 ∣ L) (phase : ZMod 2) : Finset TV :=
  Finset.univ.filter fun x ↦ checkerboardSevenBlack he phase x

theorem mark_pair (he : 2 ∣ L) (phase : ZMod 2) (x z : TV) (h : (Γ).Adj x z) :
    mark (permitted he phase) x + mark (permitted he phase) z = 1 := by
  have hn := checkerboardSevenBlack_adj he phase h
  cases hx : checkerboardSevenBlack he phase x <;>
    cases hz : checkerboardSevenBlack he phase z <;> simp [mark, permitted, hx, hz] at hn ⊢

theorem torus_dimer (ht : SmallChecked) (hD : 8 ≤ D) (he : 2 ∣ L) (phase : ZMod 2)
    {H : Finset TV} (hH : H ⊆ permitted he phase) (y : H → Fin 2) (B : Finset TV) :
    DimerBound Γ D H (permitted he phase) y B := by
  exact dimer_of_active ht hD (CheckerboardNine.active_cut (by omega)) hH y B (mark_pair he phase)

end PEPSProofs.ReadoutBorn.CheckerboardEight
