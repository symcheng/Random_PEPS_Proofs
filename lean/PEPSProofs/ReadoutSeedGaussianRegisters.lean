import PEPSProofs.ReadoutSeedSiteRegisters
import PEPSProofs.ReadoutClosedRows
import PEPSProofs.GraphGaussian

/-! The native site's Gaussian sample has independent standard entries after
separating the exterior and internal virtual registers. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

noncomputable instance seedBoundaryAtFintype (S : Finset V) (v : SeedRemaining (G := G) S) :
    Fintype (SeedBoundaryAt S v) := Fintype.ofFinite _

noncomputable instance seedInternalAtFintype (S : Finset V) (v : SeedRemaining (G := G) S) :
    Fintype (SeedInternalAt S v) := Fintype.ofFinite _

abbrev SeedExteriorRegister (S : Finset V) (v : SeedRemaining (G := G) S) (D : ℕ) :=
  SeedBoundaryAt S v → Fin D

abbrev SeedLocalRegister (S : Finset V) (v : SeedRemaining (G := G) S) (D p : ℕ) :=
  Fin p × (SeedInternalAt S v → Fin D)

noncomputable instance seedExteriorRegisterFintype (S : Finset V) (v : SeedRemaining (G := G) S) (D : ℕ) :
    Fintype (SeedExteriorRegister S v D) := Fintype.ofFinite _

noncomputable instance seedLocalRegisterFintype (S : Finset V) (v : SeedRemaining (G := G) S) (D p : ℕ) :
    Fintype (SeedLocalRegister S v D p) := Fintype.ofFinite _

noncomputable instance seedGroupedRegisterFintype (S : Finset V) (v : SeedRemaining (G := G) S) (D p : ℕ) :
    Fintype (SeedExteriorRegister S v D × SeedLocalRegister S v D p) := instFintypeProd _ _

def seedCoordinateEquiv (S : Finset V) (v : SeedRemaining (G := G) S) :
    (Fin p × Fin (Fintype.card (SiteIndex G D v.val))) ≃
      SeedExteriorRegister S v D × SeedLocalRegister S v D p :=
  ((Equiv.refl _).prodCongr ((Fintype.equivFin (SiteIndex G D v.val)).symm.trans (seedSiteLabels S v))).trans
    { toFun := fun x ↦ (x.2.2, x.1, x.2.1)
      invFun := fun x ↦ (x.2.1, x.2.2, x.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

def seedSiteGaussian (S : Finset V) (v : SeedRemaining (G := G) S)
    (x : gaussianGraphSiteSample G D p v.val) :
    EuclideanSpace ℂ (SeedExteriorRegister S v D × SeedLocalRegister S v D p) :=
  sampleEquiv (reindexSample (seedCoordinateEquiv S v) x)

theorem seedSiteGaussian_measurePreserving (S : Finset V) (v : SeedRemaining (G := G) S) :
    MeasurePreserving (seedSiteGaussian (D := D) (p := p) S v)
      (law (Fin p × Fin (Fintype.card (SiteIndex G D v.val))))
      (stdGaussian (EuclideanSpace ℂ (SeedExteriorRegister S v D × SeedLocalRegister S v D p))) := by
  have hp : MeasurePreserving
      (sampleEquiv (ι := SeedExteriorRegister S v D × SeedLocalRegister S v D p))
      (law (SeedExteriorRegister S v D × SeedLocalRegister S v D p))
      (stdGaussian (EuclideanSpace ℂ (SeedExteriorRegister S v D × SeedLocalRegister S v D p))) :=
    ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
  exact hp.comp (reindexSample_measurePreserving (seedCoordinateEquiv S v))

set_option maxHeartbeats 1000000 in
theorem seedSiteGaussian_cutCoordinate (S : Finset V) (v : SeedRemaining (G := G) S)
    (x : gaussianGraphSamples G D p) (s : Fin p)
    (k : (seedCut (G := G) Sᶜ).InternalEdge → Fin D)
    (b : (seedCut (G := G) S).BoundaryEdge → Fin D) :
    gaussianGraphRows x v.val s ((seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm)) =
      (Real.sqrt 2 : ℂ)⁻¹ * seedSiteGaussian S v (x v.val) ((fun e ↦ b e.val), s, (fun e ↦ k e.val)) := by
  let i := (seedCut (G := G) Sᶜ).cutAtSite v k (b ∘ (seedBoundaryEquiv S).symm)
  let q : SeedExteriorRegister S v D × SeedLocalRegister S v D p := ((fun e ↦ b e.val), s, (fun e ↦ k e.val))
  have hq : seedCoordinateEquiv S v (s, (Fintype.equivFin _) i) = q := by
    let e := Fintype.equivFin (SiteIndex G D v.val)
    change ((seedSiteLabels S v (e.symm (e i))).2, s, (seedSiteLabels S v (e.symm (e i))).1) = q
    rw [Equiv.symm_apply_apply, seedSiteLabels_cutAtSite]
  let y := reindexSample (seedCoordinateEquiv (D := D) (p := p) S v) (x v.val)
  have hc := congrFun (QICLean.HaarProjection.coordinate_eq y) q
  change coordinate (s, (Fintype.equivFin _) i) (x v.val) = _
  rw [← (seedCoordinateEquiv (D := D) (p := p) S v).symm_apply_apply (s, (Fintype.equivFin _) i), hq]
  rw [← coordinate_reindexSample]
  simpa only [q, seedSiteGaussian, y, Pi.smul_apply, smul_eq_mul] using hc

end PEPSProofs.ReadoutBorn
