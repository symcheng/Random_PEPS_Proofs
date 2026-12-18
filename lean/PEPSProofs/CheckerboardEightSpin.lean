import PEPSProofs.CheckerboardEightPrice

/-! The finite D = 8 row comparison and its use for every even torus.
Keep the kernel computation out of the symbolic lemmas. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

set_option maxHeartbeats 0 in
theorem checked : Checked := by
  unfold Checked
  decide +kernel

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal ComplexOrder

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem spin_activity (hD : 8 ≤ D) (he : 2 ∣ L) (phase : ZMod 2)
    (H K : Finset TV) (y : H → Fin 2) (hHK : H ⊆ K) (hK : ∀ x ∈ K, color he phase x = 0)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2) :
    (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂gaussianGraphLaw Γ D 2) ^
        (1 / 2 : ℝ) ≤
      ENNReal.ofReal (price L S.card (supportBoundaryCount Γ S) (totalCost he phase S)) := by
  exact price_activity checked hD he phase H K y hHK hK B S v hv hvK hS a

end PEPSProofs.ReadoutBorn.CheckerboardEight
