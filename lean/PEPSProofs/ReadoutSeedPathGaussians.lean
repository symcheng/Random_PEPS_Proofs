import PEPSProofs.ReadoutSeedGaussianRegisters
import PEPSProofs.ReadoutSeedPathRegisters
import PEPSProofs.ReadoutSeedPathKernel

/-! Relabel the native endpoint and center Gaussian tensors by their
ordinary path-bond coordinates. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def seedPathLocalCongr {I : Type*} [Fintype I]
    (S : Finset V) (v : SeedRemaining (G := G) S) (e : (SeedInternalAt S v → Fin D) ≃ I) :
    EuclideanSpace ℂ (SeedExteriorRegister S v D × SeedLocalRegister S v D 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℂ (SeedExteriorRegister S v D × (Fin 2 × I)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr e))

def seedPathLocalGaussian {I : Type*} [Fintype I]
    (S : Finset V) (v : SeedRemaining (G := G) S) (e : (SeedInternalAt S v → Fin D) ≃ I)
    (a : gaussianGraphSiteSample G D 2 v.val) : EuclideanSpace ℂ (SeedExteriorRegister S v D × (Fin 2 × I)) :=
  seedPathLocalCongr S v e (seedSiteGaussian S v a)

theorem seedPathLocalGaussian_measurePreserving {I : Type*} [Fintype I]
    (S : Finset V) (v : SeedRemaining (G := G) S) (e : (SeedInternalAt S v → Fin D) ≃ I) :
    MeasurePreserving (seedPathLocalGaussian S v e)
      (law (Fin 2 × Fin (Fintype.card (SiteIndex G D v.val))))
      (stdGaussian (EuclideanSpace ℂ (SeedExteriorRegister S v D × (Fin 2 × I)))) := by
  have h : MeasurePreserving (seedPathLocalCongr S v e)
      (stdGaussian (EuclideanSpace ℂ (SeedExteriorRegister S v D × SeedLocalRegister S v D 2)))
      (stdGaussian (EuclideanSpace ℂ (SeedExteriorRegister S v D × (Fin 2 × I)))) :=
    ⟨(seedPathLocalCongr S v e).continuous.measurable, stdGaussian_map (seedPathLocalCongr S v e)⟩
  exact h.comp (seedSiteGaussian_measurePreserving S v)

theorem seedPathLocalGaussian_cutCoordinate {I : Type*} [Fintype I]
    (S : Finset V) (v : SeedRemaining (G := G) S) (e : (SeedInternalAt S v → Fin D) ≃ I)
    (x : gaussianGraphSamples G D 2) (s : Fin 2)
    (k : (seedCut (G := G) Sᶜ).InternalEdge → Fin D)
    (b : (seedCut (G := G) S).BoundaryEdge → Fin D) :
    gaussianGraphRows x v.val s ((seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm)) =
      (Real.sqrt 2 : ℂ)⁻¹ *
        seedPathLocalGaussian S v e (x v.val) ((fun a ↦ b a.val), s, e (fun a ↦ k a.val)) := by
  rw [seedSiteGaussian_cutCoordinate]
  congr 1
  simp only [seedPathLocalGaussian, seedPathLocalCongr, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm]
  change _ = seedSiteGaussian S v (x v.val) ((fun a ↦ b a.val), s, e.symm (e (fun a ↦ k a.val)))
  rw [Equiv.symm_apply_apply]

end PEPSProofs.ReadoutBorn
