import PEPSProofs.CheckerboardSevenBondPairNative

/-! Separate the positive incoming counts from the unique remaining scalar at zero. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {black : TorusVertex L L → Bool} {C R U T : Finset (TorusVertex L L)}
  {p q : TorusVertex L L → ℕ} {b : CheckerboardSevenBlock} {k : ℕ}

theorem pair_move (hs : SmallTrace) {H : Finset TV} (y : H → Fin 2) (B : Finset TV)
    (hH : ∀ v ∈ H, black v = true) (hm : Move black U p T q b k)
    (hb : b.internalEdge = 1) (hk : k = 0) :
    afterSeed Γ H y B T U (ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (ENNReal.ofReal (tracedTarget b k : ℝ)) := by
  cases hm with
  | dark | light => contradiction
  | @pair T p x v w i j hx hv ha _ hl hi hj _ _ _ =>
    rw [hk]
    have hw : v ∉ H := fun h ↦ Bool.false_ne_true (hl.symm.trans (hH v h))
    exact plain_dimer hs y B hx hv ha hw hi hj

theorem transfer_cases :
    (∑ b : CheckerboardSevenBlock, b.capacity) = 12 ∧
      ∀ b : CheckerboardSevenBlock, b.capacity ≤ 2 := by
  decide +kernel

/-- These are genuine multi-block integral estimates. The last recipient
takes at least one direction sent by an earlier step of this segment. -/
def Transfers (black : TV → Bool) (C R H : Finset TV) (y : H → Fin 2) (B : Finset TV) : Prop :=
  SegmentChecks (fun b k ↦ 0 < k ∧ k ≤ b.capacity) black C R H y B

theorem segments_of_transfer (ht : SmallTrace) {H B : Finset TV} {y : H → Fin 2}
    (hH : ∀ v ∈ H, black v = true) (hc : Transfers black C R H y B) :
    SegmentChecks needsSegment black C R H y B := by
  intro W U T p q b k a z A Z ho hp hm hr hs hb
  by_cases hk : 0 < k
  · exact hc ho hp hm hr hs ⟨hk, move_capacity hm hp⟩
  have hk₀ := Nat.eq_zero_of_not_pos hk
  obtain ⟨rfl, rfl, rfl⟩ := settled_empty ho (settled_before hp hm hs hk₀)
  rw [one_mul, one_mul]
  exact pair_move ht y B hH hm (Or.resolve_right hb hk) hk₀

end PEPSProofs.ReadoutBorn.CheckerboardSeven
