import PEPSProofs.GaugeGroupingPairedWeights
import PEPSProofs.GaugeGroupingGaussianCoords

/-! Almost-sure positivity of the common normalization for the Gaussian torus weights. -/

open TNLean.PEPS ManyBody QICLean.ComplexGaussian MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace PEPSProofs.GaugeGrouping

variable {L p D : ℕ} [NeZero L]

private def gaugeSampleToNative (x : TorusGaugeSample L p D) : nativeTorusSamples L D p :=
  fun v ↦ pairSample (fun i ↦ (x ((v,i),0), x ((v,i),1)))

private theorem gaugeSampleToNative_measurePreserving :
    MeasurePreserving (gaugeSampleToNative (L := L) (p := p) (D := D))
      (law (TorusVertex L L × TorusEntry p D)) (nativeTorusLaw L D p) := by
  exact (measurePreserving_pi _ _ (fun _ ↦ pairSample_measurePreserving)).comp
    (packedGaussianPairs_measurePreserving (Function.Embedding.refl (TorusVertex L L × TorusEntry p D)))

private theorem gaugeSampleToNative_coordinate (x : TorusGaugeSample L p D)
    (v : TorusVertex L L) (i : TorusEntry p D) :
    coordinate i (gaugeSampleToNative x v) = coordinate (v,i) x := by
  rw [gaugeSampleToNative, pairSample_coordinate, coordinate_apply]
  congr 1
  apply Complex.ext <;> simp [pairComplex, Complex.mul_re, Complex.mul_im]

variable [Fact (1 < L)] [Fact (2 < L)]

/-- The norm in the sign and relative MSE is precisely the TNLean graph norm. -/
private theorem torusGaugeNormSq_eq_graphSquaredNorm (x : TorusGaugeSample L p D) :
    torusGaugeNormSq x = graphSquaredNorm
      (gaussianGraphRows (nativeSamplesToGraph (gaugeSampleToNative x))) := by
  rw [gaussianGraphRows_nativeSamplesToGraph]
  have he (v : TorusVertex L L) (i : IncidentEdge (torusGraph L L) v → Fin D) (s : Fin p) :
      torusGaugeTensor x v i s = nativeRowsToSquare (nativeTorusGaussianRows (gaugeSampleToNative x)) v s i := by
    rw [nativeRowsToSquare_apply]
    exact (gaugeSampleToNative_coordinate x v (s,nativeTorusSiteIndexEquiv v i)).symm
  unfold torusGaugeNormSq graphSquaredNorm
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [graphInsertedBondNetwork_one, Complex.sq_norm]
  congr 1
  unfold graphBondNetwork stateCoeff siteRowsTensor
  exact Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ he v _ _

/-- The Gaussian normalization used in every sampling representation is positive almost surely. -/
theorem torusGaugeNormSq_ae_pos (hp : 2 ≤ p) (hD : 2 ≤ D) :
    ∀ᵐ x ∂law (TorusVertex L L × TorusEntry p D), 0 < torusGaugeNormSq x := by
  have hgraph : ∀ᵐ y ∂gaussianGraphLaw (torusGraph L L) D p, 0 < graphSquaredNorm (gaussianGraphRows y) := by
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := torusGraph L L) (D := D) (p := p)
      (by omega) (by omega)] with y hy
    rw [graphSquaredNorm_eq_partialContraction _ (by omega) (by omega)]
    exact mul_pos (by positivity) (hy Finset.univ)
  have hmp := (nativeSamplesToGraph_measurePreserving (L := L) (D := D) (p := p)).comp
    gaugeSampleToNative_measurePreserving
  filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually hgraph] with x hx
  rw [torusGaugeNormSq_eq_graphSquaredNorm]
  exact hx

end PEPSProofs.GaugeGrouping
