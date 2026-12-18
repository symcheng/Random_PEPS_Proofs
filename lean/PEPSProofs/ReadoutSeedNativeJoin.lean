import PEPSProofs.ReadoutSeedNativePathEntry
import PEPSProofs.ReadoutSeedNativeSource
import PEPSProofs.ReadoutSeedPathKernelEntry

/-! Join the actual normalized cut amplitude to the arbitrary-exterior
path model at each physical and ancillary output coordinate. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace SeedGraphPath

def readoutPhysicalEquiv (P : SeedGraphPath (G := G)) :
    (SeedRemaining (G := G) P.sites → Fin 2) ≃ SeedPathPhysical :=
  (((Equiv.arrowCongr P.vertex.symm (Equiv.refl _)).trans seedDependentTriple).trans
    { toFun := fun o ↦ (o.2.1, o.1, o.2.2)
      invFun := fun o ↦ (o.2.1, o.1, o.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })

omit [DecidableRel G.Adj] in
theorem readoutPhysicalEquiv_apply (P : SeedGraphPath (G := G))
    (s : SeedRemaining (G := G) P.sites → Fin 2) :
    P.readoutPhysicalEquiv s = (s (P.vertex 1), s (P.vertex 0), s (P.vertex 2)) := rfl

theorem native_path_join (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (U : Finset V) (hU : P.sites ⊆ U) (s : SeedRemaining (G := G) P.sites → Fin 2)
    (t : P.ExteriorRows D) :
    (∑ b : (seedCut (G := G) P.sites).BoundaryEdge → Fin D,
      (seedCut (G := G) P.sitesᶜ).cutAmplitude (gaussianGraphRows x) U (fun v ↦ Sum.inl (s v))
        (b ∘ (seedBoundaryEquiv P.sites).symm) *
        seedExteriorUnit (seedCut (G := G) P.sites) (gaussianGraphRows x) U (b, t)) =
      (1 / 8 : ℂ) * seedTripleVector (P.boundarySource (gaussianGraphRows x) U).ofLp seedPathKernel
        (P.leftGaussian (x (P.vertex 0).val)) (P.centerGaussian (x (P.vertex 1).val))
        (P.rightGaussian (x (P.vertex 2).val)) (P.readoutPhysicalEquiv s, t) := by
  classical
  rw [seedPathKernel_entry, Finset.mul_sum, ← (P.boundaryTriples D).sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [P.boundarySource_apply, P.boundaryTriples_apply, P.readoutPhysicalEquiv_apply, P.cutAmplitude_active x U hU s b]
  ring

end SeedGraphPath

end PEPSProofs.ReadoutBorn
