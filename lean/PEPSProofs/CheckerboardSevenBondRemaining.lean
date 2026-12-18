import PEPSProofs.CheckerboardSevenBondWitness

/-! Application to the cuts left after covering whole segments at the joint price. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
variable {T : Finset (TorusVertex L L)} {x v : TorusVertex L L} {i j : Fin 3}
variable {H B C R U W : Finset (TorusVertex L L)} {black : TorusVertex L L → Bool}
  {p q : TorusVertex L L → ℕ} {A Z a z : ℝ≥0∞} {k : ℕ} {b : CheckerboardSevenBlock}

/-- Only a whole segment that has no cover at the allotted product needs a new
integral estimate. The two bounds must still hold on the same actual cut. -/
def Remaining (black : TV → Bool) (C R H : Finset TV) (y : H → Fin 2) (B : Finset TV) : Prop :=
  ∀ {W U T : Finset TV} {p q : TV → ℕ} {b : CheckerboardSevenBlock} {k : ℕ}
    {a z A Z : ℝ≥0∞}, Outstanding black C R W U p a z → Pending black U p →
    Move black U p T q b k → Route black C T q A Z → settled C T q →
    0 < k → k ≤ b.capacity → T.card + 3 ≤ W.card →
    (whiteOutside black U W → b.internalEdge = 1) → Encounter black C R H B T W →
    let a' := a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ)
    let z' := z * ENNReal.ofReal (tracedTarget b k : ℝ)
    ¬ Fits H B T W a' z' → Shared H y B T W a' z'

theorem remaining_of_transfers {y : H → Fin 2} (hc : Transfers black C R H y B) :
    Remaining black C R H y B := by
  intro W U T p q b k a z A Z ho hp hm hr hs hk hk' _ _ _ a' z' _
  exact ⟨a', z', hc ho hp hm hr hs ⟨hk, hk'⟩, le_rfl⟩

theorem closes_of_remaining {y : H → Fin 2} (hH : ∀ w ∈ H, black w = true)
    (hc : Remaining black C R H y B) : Closes black C R (Shared H y B) := by
  intro W U T p q b k a z A Z ho hp hm hr hs
  by_cases hf : Fits H B T W (a * ENNReal.ofReal (checkerboardSevenInverseEndpoint b k : ℝ))
      (z * ENNReal.ofReal (tracedTarget b k : ℝ))
  · exact hf.sound y
  obtain ⟨hk, hk', hsize, hwhite, hbad⟩ := segment_conditions hH ho hp hm hr hs hf
  exact hc ho hp hm hr hs hk hk' hsize hwhite hbad hf

theorem shared_remainder {y : H → Fin 2} (hH : ∀ w ∈ H, black w = true)
    (hc : Remaining black C W H y B) (hr : Route black C W 0 A Z) :
    ∃ u w : ℝ≥0∞, u * w ≤ A * Z ∧
      afterSeed Γ H y B C W u w := by
  obtain ⟨u, w, hs, hw⟩ := shared_route (closes_of_remaining hH hc) hr
  exact ⟨u, w, hw, hs⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
