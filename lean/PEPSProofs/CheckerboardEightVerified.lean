import PEPSProofs.CheckerboardEightWindow
import PEPSProofs.CheckerboardEightSpin

/-! Insert the angular, spin and colored window certificates into the
component estimate and the joint guarantee for the binary sampler. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem small_checked : SmallChecked := by
  intro a ha
  rcases ha with rfl | rfl
  · decide +kernel
  · decide +kernel

open scoped ENNReal
open TNLean.PEPS (TorusVertex torusGraph)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem component (hD : 8 ≤ D) (hL : 4 ≤ L) (he : 2 ∣ L) (phase : ZMod 2)
    (H : Finset TV) (y : H → Fin 2) (v : TV) (r : ℕ) (a : Fin 2)
    (hf : v ∉ H) (hK : insert v H ⊆ permitted he phase)
    (S : Finset TV) (hS : S ∈ exteriorRootComponents Γ (torusPrefixBall v r) v) :
    CheckerboardDirect.moment D H y v r a 1 S ≤ ENNReal.ofReal (startCost D * shapeCharge he phase S) := by
  exact component_of_tables checked small_checked hD hL he phase H y v r a hf hK S hS

/-- Either checkerboard phase, fixed or adaptive order, under the original Gaussian law. -/
theorem joint (hD : 8 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n D 2
          {v | checkerboardSevenBlack he phase v = true} C β := by
  exact joint_of_window checked small_checked hD window_bound

end PEPSProofs.ReadoutBorn.CheckerboardEight
