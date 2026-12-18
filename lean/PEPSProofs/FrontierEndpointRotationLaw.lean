import PEPSProofs.FrontierAugmentedRotation
import QICLean.Probability.HaarProjection

/-! The actual graph Gaussian array admits the unitary changes of endpoint rows. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

section GaussianMatrices

variable {O I : Type*} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I]

private def rowUnitary (W : Matrix.unitaryGroup O ℂ) : Matrix.unitaryGroup (O × I) ℂ :=
  ⟨(W : Matrix O O ℂ)ᴴ ⊗ₖ (1 : Matrix I I ℂ),
    Matrix.kronecker_mem_unitary (Unitary.star_mem W.property)
      (show (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ from one_mem _)⟩

/-- Apply the chosen unitary to the row register of a standard Gaussian array. -/
def rotateEndpointSample (W : Matrix.unitaryGroup O ℂ) : Sample (O × I) ≃ₗᵢ[ℝ] Sample (O × I) :=
  (QICLean.HaarProjection.sampleEquiv.trans (QICLean.HaarProjection.starAction (rowUnitary W))).trans
    QICLean.HaarProjection.sampleEquiv.symm

theorem rotateEndpointSample_measurePreserving (W : Matrix.unitaryGroup O ℂ) :
    MeasurePreserving (rotateEndpointSample (I := I) W) (law (O × I)) (law (O × I)) :=
  ⟨(rotateEndpointSample (I := I) W).continuous.measurable,
    stdGaussian_map (rotateEndpointSample (I := I) W)⟩

theorem rotateEndpointSample_coordinate (W : Matrix.unitaryGroup O ℂ) (y : Sample (O × I))
    (a : O) (i : I) :
    coordinate (a, i) (rotateEndpointSample W y) =
      ∑ b : O, (W : Matrix O O ℂ) a b * coordinate (b, i) y := by
  open QICLean.HaarProjection in
  have h_coordinate (v : Sample (O × I)) (k : O × I) :
      coordinate k v = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (sampleEquiv v) k := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (coordinate_eq v) k
  open QICLean.HaarProjection in
  have h_rot : sampleEquiv (rotateEndpointSample W y) =
      starAction (rowUnitary W) (sampleEquiv y) := by
    simp [rotateEndpointSample]
  rw [h_coordinate, h_rot]
  change _ * (QICLean.HaarProjection.starAction (rowUnitary W)
    (QICLean.HaarProjection.sampleEquiv y)).ofLp (a, i) = _
  rw [QICLean.HaarProjection.ofLp_starAction]
  simp only [Matrix.star_eq_conjTranspose, rowUnitary, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h_coordinate]
  ring

end GaussianMatrices

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private instance (c : Cut G) (v : c.Remaining) : DecidableEq (c.EndpointRows v D p) :=
  Classical.decEq _
private instance (c : Cut G) (v : c.Remaining) : DecidableEq (c.EndpointColumns v D) :=
  Classical.decEq _

/-- The row rotation of an endpoint, transported back to the graph's native site indices. -/
def nativeEndpointRotation (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) :
    gaussianGraphSiteSample G D p v.val ≃ₗᵢ[ℝ] gaussianGraphSiteSample G D p v.val :=
  (c.endpointSampleIsometry v).trans
    ((rotateEndpointSample W).trans (c.endpointSampleIsometry v).symm)

theorem nativeEndpointRotation_measurePreserving (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) :
    MeasurePreserving (c.nativeEndpointRotation v W) (gaussianGraphSiteLaw G D p v.val)
      (gaussianGraphSiteLaw G D p v.val) :=
  ⟨(c.nativeEndpointRotation v W).continuous.measurable, stdGaussian_map (c.nativeEndpointRotation v W)⟩

/-- Apply the row rotation to one native graph site, preserving every other site's sample. -/
def rotateGraphEndpoint (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) (z : gaussianGraphSamples G D p) :
    gaussianGraphSamples G D p :=
  let e := gaussianGraphSplit G D p v.val
  e.symm ((e z).1, c.nativeEndpointRotation v W (e z).2)

theorem rotateGraphEndpoint_measurePreserving (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) :
    MeasurePreserving (c.rotateGraphEndpoint v W) (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) := by
  have he := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v.val
  have hf := (MeasurePreserving.id (gaussianGraphOutsideLaw G D p v.val)).prod
    (c.nativeEndpointRotation_measurePreserving v W)
  exact he.symm.comp (hf.comp he)

private theorem nativeEndpointRotation_coordinate (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) (y : gaussianGraphSiteSample G D p v.val)
    (a : c.EndpointRows v D p) (i : c.EndpointColumns v D) :
    coordinate ((c.endpointSampleIndex v).symm (a, i)) (c.nativeEndpointRotation v W y) =
      ∑ b, conj ((W : Matrix (c.EndpointRows v D p) (c.EndpointRows v D p) ℂ) a b) *
        coordinate ((c.endpointSampleIndex v).symm (b, i)) y := by
  have h := c.endpointSample_coordinate v (c.nativeEndpointRotation v W y) (a, i)
  have hr : c.endpointSampleIsometry v (c.nativeEndpointRotation v W y) =
      rotateEndpointSample W (c.endpointSampleIsometry v y) := by simp [nativeEndpointRotation]
  rw [hr, rotateEndpointSample_coordinate] at h
  simp_rw [c.endpointSample_coordinate] at h
  have he := congrArg conj h.symm
  simpa only [map_sum, map_mul, starRingEnd_self_apply] using he

/-- On the original tensor array the law-preserving map acts by the very same
local row rotation used in the deterministic cut-amplitude identity. -/
theorem rotateGraphEndpoint_rows (c : Cut G) (v : c.Remaining)
    (W : Matrix.unitaryGroup (c.EndpointRows v D p) ℂ) (z : gaussianGraphSamples G D p) :
    gaussianGraphRows (c.rotateGraphEndpoint v W z) =
      c.rotatedEndpointRows v (W : Matrix (c.EndpointRows v D p) (c.EndpointRows v D p) ℂ)
        (gaussianGraphRows z) := by
  let e := gaussianGraphSplit G D p v.val
  funext w
  by_cases hw : w = v.val
  · subst w
    have hnew : c.rotateGraphEndpoint v W z v.val = c.nativeEndpointRotation v W (z v.val) :=
      splitFreshVertex_symm_root v.val ((e z).1, c.nativeEndpointRotation v W (e z).2)
    funext s j
    simp only [gaussianGraphRows, hnew, rotatedEndpointRows, Function.update_self]
    have he := c.nativeEndpointRotation_coordinate v W (z v.val)
      (s, (c.localIndexEquiv v j).2) (c.localIndexEquiv v j).1
    have hini : (c.endpointSampleIndex v).symm
        ((s, (c.localIndexEquiv v j).2), (c.localIndexEquiv v j).1) =
        (s, Fintype.equivFin _ j) := by
      simp [endpointSampleIndex, endpointMatrixIndex]
    rw [hini] at he
    exact he
  · simp only [rotatedEndpointRows, Function.update_of_ne hw]
    have hnew : c.rotateGraphEndpoint v W z w = z w :=
      splitFreshVertex_symm_off_root v.val ((e z).1, c.nativeEndpointRotation v W (e z).2) ⟨w, hw⟩
    funext s j
    simp only [gaussianGraphRows, hnew]


/-- The exact normalized augmented cut at that endpoint transforms by the
unitary conjugation when its graph sample is rotated. -/
theorem endpointNormalized_rotateGraph (c : Cut G) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ) (z : gaussianGraphSamples G D p) :
    let E := c.endpointAction S v (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    c.endpointNormalized (gaussianGraphRows (c.rotateGraphEndpoint v.val W z)) U S v =
      E * c.endpointNormalized (gaussianGraphRows z) U S v * Eᴴ := by
  classical
  dsimp only
  rw [c.rotateGraphEndpoint_rows v.val W z]
  exact c.endpointNormalized_rotate (gaussianGraphRows z) U S v hv W

/-- Averaging any measurable statistic of the exact augmented density is
invariant under a fixed endpoint unitary. -/
theorem endpointNormalized_integral_rotateGraph (c : Cut G) (U S : Finset V)
    (v : c.AugmentedSite S) (hv : v.val.val ∈ U)
    (W : Matrix.unitaryGroup (c.EndpointRows v.val D p) ℂ)
    (F : Matrix (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p)
      (c.EndpointRows v.val D p × c.OtherGroupedLabels S v D p) ℂ → ℝ)
    (hF : Measurable (fun z : gaussianGraphSamples G D p ↦ F
      (c.endpointNormalized (gaussianGraphRows z) U S v))) :
    let E := c.endpointAction S v (W : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ)
    (∫ z, F (E * c.endpointNormalized (gaussianGraphRows z) U S v * Eᴴ) ∂gaussianGraphLaw G D p) =
      ∫ z, F (c.endpointNormalized (gaussianGraphRows z) U S v) ∂gaussianGraphLaw G D p := by
  dsimp only
  simp_rw [← c.endpointNormalized_rotateGraph U S v hv W]
  have h := c.rotateGraphEndpoint_measurePreserving v.val W
  have hInt := integral_map (μ := gaussianGraphLaw G D p) h.measurable.aemeasurable
    (f := fun z ↦ F (c.endpointNormalized (gaussianGraphRows z) U S v))
    hF.aestronglyMeasurable
  rw [h.map_eq] at hInt
  exact hInt.symm


end

end PEPSProofs.FrontierFive.Cut
