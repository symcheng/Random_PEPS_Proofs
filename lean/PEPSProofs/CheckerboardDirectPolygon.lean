import PEPSProofs.CheckerboardDirectTail
import PEPSProofs.CheckerboardContour

/-! Discharge both polygon hypotheses for the direct exterior sum. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)

variable {D : ℕ}

theorem exterior_tail (hD : 10 ≤ D) :
    ∃ (s ρ C : ℝ) (N : ℕ), 0 < s ∧ s < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)], N ≤ n →
      ∀ (H : Finset (TorusVertex n n)) (y : H → Fin 2) (v : TorusVertex n n),
        v ∉ H → (∀ x ∈ insert v H, ∀ z ∈ insert v H, ¬(torusGraph n n).Adj x z) →
        ∀ (R : ℕ) (a : Fin 2),
          ∑ S ∈ exteriorRootComponents (torusGraph n n) (torusPrefixBall v R) v,
            moment D H y v R a s S ≤ ENNReal.ofReal (C * ρ ^ R) := by
  exact summed hD checkerboard_polygon_tight.1 checkerboard_polygon_tight.2

end PEPSProofs.ReadoutBorn.CheckerboardDirect
