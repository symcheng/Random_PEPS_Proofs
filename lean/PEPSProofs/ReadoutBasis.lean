import PEPSProofs.ReadoutLocal
import PEPSProofs.FrontierEndpointRotationLaw

/-! A fixed measurement basis is a unitary coordinate change on the physical
row. The original law is invariant under the prescribed change at all sites. -/

open MeasureTheory
open scoped Matrix BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- Rows expressed in the fixed measurement basis with W as the basis
change from the original coordinates to the measured coordinates. -/
def basisRows (W : V → Matrix.unitaryGroup (Fin p) ℂ) (A : SiteRows G D p) : SiteRows G D p :=
  fun v a i ↦ ∑ b : Fin p, (W v : Matrix (Fin p) (Fin p) ℂ) a b * A v b i

private def siteBasisSample (W : V → Matrix.unitaryGroup (Fin p) ℂ) (v : V) :
    gaussianGraphSiteSample G D p v ≃ₗᵢ[ℝ] gaussianGraphSiteSample G D p v :=
  FrontierFive.Cut.rotateEndpointSample (I := Fin (Fintype.card (SiteIndex G D v))) (W v)

def basisSample (W : V → Matrix.unitaryGroup (Fin p) ℂ) :
    gaussianGraphSamples G D p ≃ᵐ gaussianGraphSamples G D p :=
  MeasurableEquiv.piCongrRight fun v ↦ (siteBasisSample (G := G) (D := D) W v).toHomeomorph.toMeasurableEquiv

theorem basisSample_measurePreserving (W : V → Matrix.unitaryGroup (Fin p) ℂ) :
    MeasurePreserving (basisSample (G := G) (D := D) W)
      (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) :=
  measurePreserving_pi _ _ fun v ↦ FrontierFive.Cut.rotateEndpointSample_measurePreserving
    (I := Fin (Fintype.card (SiteIndex G D v))) (W v)

theorem gaussianGraphRows_basisSample (W : V → Matrix.unitaryGroup (Fin p) ℂ)
    (z : gaussianGraphSamples G D p) :
    gaussianGraphRows (basisSample W z) = basisRows W (gaussianGraphRows z) := by
  funext v a i
  change QICLean.ComplexGaussian.coordinate (a, Fintype.equivFin _ i)
    (siteBasisSample W v (z v)) = _
  exact FrontierFive.Cut.rotateEndpointSample_coordinate (W v) (z v) a (Fintype.equivFin _ i)

/-- True-history expectation in a fixed basis is the same expectation in the
standard coordinates. The whole input is changed once for all histories. -/
theorem integral_stepError_basisRows (W : V → Matrix.unitaryGroup (Fin 2) ℂ)
    (q : ℝ) (H : Finset V) (B : Finset V) (v : V) :
    (∫ z, stepError (basisRows W (gaussianGraphRows z)) q H B v ∂gaussianGraphLaw G D 2) =
      ∫ z, stepError (gaussianGraphRows z) q H B v ∂gaussianGraphLaw G D 2 := by
  simp_rw [← gaussianGraphRows_basisSample W]
  exact (basisSample_measurePreserving (G := G) (D := D) W).integral_comp'
    (fun z ↦ stepError (gaussianGraphRows z) q H B v)

end PEPSProofs.ReadoutBorn
