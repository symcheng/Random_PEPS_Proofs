import PEPSProofs.ReadoutSeedNativeMoment
import PEPSProofs.FrontierCutPositivity

/-! The seed cost applies almost surely under the original tensor law.
On square tori of side at least four two consecutive edges with distinct
endpoints give an induced three-site path. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ComplexOrder ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem seedNativePath_inverse_fourth_ae (P : SeedGraphPath (G := G)) {n : ℕ} (U : Finset V)
    (hU : P.sites ⊆ U) :
    ∀ᵐ x ∂gaussianGraphLaw G (n + 1) 2,
      (∫⁻ w, seedInverseFourth
        (partialContraction (gaussianGraphRows (P.patchPath x w)) U /
          partialContraction (gaussianGraphRows (P.patchPath x w)) (U \ P.sites))
        ∂P.freshPathLaw (n + 1)) ≤ nativePathConditionalCost (n + 1) := by
  filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := n + 1) (p := 2) (by omega) (by decide)] with x hx
  let c := seedCut (G := G) P.sites
  have hnn := Complex.nonneg_iff.mp (c.cutGram_posSemidef (gaussianGraphRows x) U).trace_nonneg
  have hpos : 0 < (c.cutGram (gaussianGraphRows x) U).trace.re := by
    apply lt_of_le_of_ne hnn.1
    intro he
    exact hx c U (Complex.ext he.symm hnn.2.symm)
  exact seedNativePath_inverse_fourth_bound P x U hU hpos

def seedTorusGraphPath {L : ℕ} [NeZero L] [Fact (1 < L)]
    [LinearOrder (TorusVertex L L)] (hL : 4 ≤ L) (a b c : TorusVertex L L)
    (hab : (torusGraph L L).Adj a b) (hbc : (torusGraph L L).Adj b c) (hac : a ≠ c) :
    SeedGraphPath (G := torusGraph L L) :=
  ⟨a, b, c, hab, hbc, hac, seedTorus_third_endpoint_not_adj hL hab hbc⟩

end PEPSProofs.ReadoutBorn
