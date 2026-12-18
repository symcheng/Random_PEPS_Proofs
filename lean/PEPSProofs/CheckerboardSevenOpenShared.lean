import PEPSProofs.CheckerboardSevenOpenSegment
import PEPSProofs.CheckerboardSevenBondShared

/-! The D=7 shared budget now requires only an unconditional product estimate. -/

open MeasureTheory
open scoped ENNReal Classical
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open CheckerboardSeven

/-- The two moments have identical refresh sets and the prescribed history.
The full exterior state has already been eliminated from both right hand sides. -/
theorem afterSeed_charge {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T W : Finset V} (ht : T ⊆ W)
    (H : Finset V) (y : H → Fin 2) (B : Finset V) :
    afterSeed G H y B T W
      (charge G T W (history H y) (B ∩ (Finset.univ \ T)))
      (charge G T W (fun _ ↦ none) (Finset.univ \ T)) := by
  exact ⟨mixed_charge ht H y B, traced_charge ht⟩

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

/-- No separate allocation of the joint price between the two estimates is required. -/
theorem shared_of_charge {T W : Finset TV} (ht : T ⊆ W)
    (H : Finset TV) (y : H → Fin 2) (B : Finset TV) {A Z : ℝ≥0∞}
    (h : charge Γ T W (history H y) (B ∩ (Finset.univ \ T)) *
      charge Γ T W (fun _ ↦ none) (Finset.univ \ T) ≤ A * Z) :
    Shared H y B T W A Z := by
  exact ⟨_, _, afterSeed_charge Γ ht H y B, h⟩

end PEPSProofs.ReadoutBorn.SevenBoundary
