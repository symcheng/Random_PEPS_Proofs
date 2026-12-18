import PEPSProofs.BornTiltExterior
import PEPSProofs.ReadoutLocal
import PEPSProofs.ReadoutSeedInactiveTrace
import PEPSProofs.FrontierContactDifference

/-! The pointwise signed deletion identity underlying
`fd:eq:checker6delete`, with the sharp Born history on the inactive cut. -/

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem cutGram_erase_removed (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (x : V) (hx : x ∈ c.removed) : c.cutGram A (U.erase x) = c.cutGram A U := by
  have h : c.cutAmplitude A (U.erase x) = c.cutAmplitude A U :=
    c.cutAmplitude_congr (fun _ ↦ rfl) (fun v ↦ Finset.mem_erase.trans
      ⟨And.right, fun hv ↦ ⟨fun e ↦ v.property (e ▸ hx), hv⟩⟩)
  simp only [Cut.cutGram, h]

/-- The identity background on the inactive vertices contributes the same
scalar to the two cut Gram traces. It cancels in their ratio. -/
theorem partialContraction_ratio_eq_cutGram_trace_ratio {D p : ℕ} (hD : D ≠ 0)
    (c : Cut G) (A B : SiteRows G D p) (U : Finset V) :
    partialContraction B (U \ c.removed) / partialContraction A (U \ c.removed) =
      (c.cutGram B U).trace.re / (c.cutGram A U).trace.re := by
  have hrep (S : Finset V) : ∀ (c : Cut G), c.removed = S → ∀ U : Finset V,
      partialContraction B (U \ S) / partialContraction A (U \ S) =
        (c.cutGram B U).trace.re / (c.cutGram A U).trace.re := by
    induction S using Finset.induction_on with
    | empty =>
        intro c hc U
        rw [Finset.sdiff_empty, c.cutGram_trace_empty hc, c.cutGram_trace_empty hc, partialContraction,
          partialContraction, div_div_div_cancel_right₀]
        exact pow_ne_zero _ (by exact_mod_cast hD)
    | insert x S hx ih =>
        intro c hc U
        let parent : Cut G := ⟨S, ∅, by simp⟩
        have hsets : U.erase x \ S = U \ insert x S := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
          tauto
        have h := ih parent rfl (U.erase x)
        rw [hsets, seedInactive_cutGram_trace parent c x hx hc B _ (Finset.notMem_erase x U),
          seedInactive_cutGram_trace parent c x hx hc A _ (Finset.notMem_erase x U)] at h
        have hx' : x ∈ c.removed := hc ▸ Finset.mem_insert_self _ _
        rw [cutGram_erase_removed c B U x hx', cutGram_erase_removed c A U x hx', ← Complex.ofReal_natCast,
          ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast hD))] at h
        exact h
  exact hrep c.removed c rfl U

private theorem cutGram_trace_ofReal (c : Cut G) (A : SiteRows G D p) (U : Finset V) :
    ((c.cutGram A U).trace.re : ℂ) = (c.cutGram A U).trace :=
  Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans
    (Complex.nonneg_iff.mp (c.cutGram_posSemidef A U).trace_nonneg).2)

private abbrev BoundaryMatrix (c : Cut G) (D : ℕ) :=
  Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ

private abbrev SelectedMatrix (c : Cut G) (D : ℕ) :=
  Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ

private def checkerboardGlue (c d : Cut G) (x : V) (hx : x ∉ c.removed)
    (hd : d.removed = insert x c.removed) (M : Matrix (SiteIndex G D x) (SiteIndex G D x) ℂ) :
    BoundaryMatrix d D →ₗ[ℂ] BoundaryMatrix c D where
  toFun := c.glueKernel d x hx hd M
  map_add' T T' := by
    ext i j
    simp [Cut.glueKernel, mul_add, Finset.sum_add_distrib]
  map_smul' a T := c.glueKernel_smul d x hx hd M T a

private def checkerboardMarginal (c : Cut G) (D : ℕ) :
    BoundaryMatrix c D →ₗ[ℂ] SelectedMatrix c D :=
  let e := c.splitBoundary (D := D)
  let reindex : BoundaryMatrix c D →ₗ[ℂ]
    Matrix ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D))
      ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) ℂ :=
    { toFun := fun T ↦ T.submatrix e.symm e.symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Matrix.partialTraceRightLM.comp reindex

/-- Insert the actual site Gram, then trace the unselected old cut legs.
The input is the child boundary in the graph's original edge indexing. -/
def checkerboardInsertion (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (M : Matrix (SiteIndex G D x) (SiteIndex G D x) ℂ) :
    BoundaryMatrix (c.fullDeletion x) D →ₗ[ℂ] SelectedMatrix c D :=
  (checkerboardMarginal c D).comp (checkerboardGlue c (c.fullDeletion x) x hx rfl M)

set_option maxHeartbeats 1500000 in
private theorem checkerboardInsertion_trace (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    (checkerboardInsertion c x hx (activityOperators A U x)
      ((c.fullDeletion x).cutState A U)).trace =
      (c.cutGram A U).trace / ((c.fullDeletion x).cutGram A U).trace := by
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  let d := c.fullDeletion x
  let hd : d.removed = insert x c.removed := rfl
  change (Matrix.partialTraceRight ((c.glueKernel d x hx hd
    (activityOperators A U x) (d.cutState A U)).submatrix
    c.splitBoundary.symm c.splitBoundary.symm)).trace = _
  rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv (c.splitBoundary (D := D)).symm,
    Cut.cutState, c.glueKernel_smul d x hx hd, ← c.cutGram_glue d x hx hd A U, Matrix.trace_smul]
  exact mul_comm _ _

set_option maxHeartbeats 1500000 in
private theorem selectedState_eq_checkerboardInsertion (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let Z := checkerboardInsertion c x hx (activityOperators A U x) ((c.fullDeletion x).cutState A U)
    c.selectedState A U = Z.trace⁻¹ • Z := by
  intro Z
  let Y := c.glueKernel (c.fullDeletion x) x hx rfl
    (activityOperators A U x) ((c.fullDeletion x).cutState A U)
  have hState : c.cutState A U = Y.trace⁻¹ • Y :=
    c.cutState_glue (c.fullDeletion x) x hx rfl A U hchild
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  have hTrace : Z.trace = Y.trace := by
    change (Matrix.partialTraceRight (Y.submatrix c.splitBoundary.symm c.splitBoundary.symm)).trace = _
    rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv (c.splitBoundary (D := D)).symm]
  change checkerboardMarginal c D (c.cutState A U) = _
  rw [hState, map_smul, hTrace]
  rfl

private theorem checkerboardInsertion_trace_real (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :
    let Z := checkerboardInsertion c x hx (activityOperators A U x) ((c.fullDeletion x).cutState A U)
    Z.trace = ((c.cutGram A U).trace.re / ((c.fullDeletion x).cutGram A U).trace.re : ℝ) := by
  dsimp only
  rw [checkerboardInsertion_trace, Complex.ofReal_div, cutGram_trace_ofReal, cutGram_trace_ofReal]

/-- The coordinate on the product of the actual selected traceless leg bases. -/
def checkerboardCoordinate (c : Cut G) (j : c.SelectedEdge → FrontierTracelessBasis.Direction D) :
    SelectedMatrix c D →ₗ[ℂ] ℂ where
  toFun Y := (Y * c.selectedProduct j).trace
  map_add' Y Z := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' a Y := by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl

private theorem trace_ratio_mul (a b a' b' : ℝ) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    a / b = a' / b' * ((a / a') / (b / b')) := by
  field_simp

set_option maxHeartbeats 1500000 in
/-- For an interior deletion, the Born-weighted selected-coordinate error
has the signed numerator and the mixed `z * z₀` denominator in
`fd:eq:checker6delete`. The two histories use the same retained rows and
the fully traced comparator uses the original rows. -/
theorem checkerboard_signedDeletion (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hD : D ≠ 0) (A : SiteRows G D p) (H U B : Finset V) (h : H → Fin p)
    (hxU : x ∈ U) (hxB : x ∈ B)
    (hpU : (c.cutGram (bornDefectRows A H h) U).trace ≠ 0)
    (hpB : (c.cutGram (bornDefectRows A H h) B).trace ≠ 0)
    (hp0 : (c.cutGram A U).trace ≠ 0)
    (hcU : ((c.fullDeletion x).cutGram (bornDefectRows A H h) U).trace ≠ 0)
    (hcB : ((c.fullDeletion x).cutGram (bornDefectRows A H h) B).trace ≠ 0)
    (hc0 : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let d := c.fullDeletion x
    let Aₕ := bornDefectRows A H h
    let X := checkerboardInsertion c x hx (activeGram Aₕ x)
    let T := d.cutState Aₕ U
    let T' := d.cutState Aₕ B
    let Z := X T
    let Z' := X T'
    let Z₀ := checkerboardInsertion c x hx (activeGram A x) (d.cutState A U)
    let z := Z.trace.re
    let z₀ := Z₀.trace.re
    let δ := X (T - T')
    bornTiltWeight A H (U \ c.removed) h * c.observedErrorAt Aₕ B U =
      bornTiltWeight A H (U \ d.removed) h / (z * z₀) *
        ∑ j : c.SelectedEdge → FrontierTracelessBasis.Direction D,
          Complex.normSq (checkerboardCoordinate c j δ -
            δ.trace * checkerboardCoordinate c j (Z'.trace⁻¹ • Z')) := by
  intro d Aₕ X T T' Z Z' Z₀ z z₀ δ
  have htrace (C : SiteRows G D p) (W : Finset V) (hxW : x ∈ W) :
      (checkerboardInsertion c x hx (activeGram C x) (d.cutState C W)).trace =
        ((c.cutGram C W).trace.re / (d.cutGram C W).trace.re : ℝ) := by
    simpa only [activityOperators, hxW, ite_true] using checkerboardInsertion_trace_real c x hx C W
  have hre (e : Cut G) (C : SiteRows G D p) (W : Finset V) (hn : (e.cutGram C W).trace ≠ 0) :
      (e.cutGram C W).trace.re ≠ 0 := fun hz ↦ hn (by rw [← cutGram_trace_ofReal, hz, Complex.ofReal_zero])
  have hzEq : z = (c.cutGram Aₕ U).trace.re / (d.cutGram Aₕ U).trace.re :=
    congrArg Complex.re (htrace Aₕ U hxU)
  have hzC : Z.trace = (z : ℂ) := by rw [hzEq]; exact htrace Aₕ U hxU
  have hz₀Eq : z₀ = (c.cutGram A U).trace.re / (d.cutGram A U).trace.re :=
    congrArg Complex.re (htrace A U hxU)
  have hz : z ≠ 0 := hzEq.symm ▸ div_ne_zero (hre c Aₕ U hpU) (hre d Aₕ U hcU)
  have hz₀ : z₀ ≠ 0 := hz₀Eq.symm ▸ div_ne_zero (hre c A U hp0) (hre d A U hc0)
  have hzC' : Z'.trace ≠ 0 := by
    rw [show Z'.trace = _ from htrace Aₕ B hxB]
    exact_mod_cast div_ne_zero (hre c Aₕ B hpB) (hre d Aₕ B hcB)
  have hTilt : bornTiltWeight A H (U \ c.removed) h =
      bornTiltWeight A H (U \ d.removed) h * (z / z₀) := by
    rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio hD c,
      partialContraction_ratio_eq_cutGram_trace_ratio hD d, hzEq, hz₀Eq]
    exact trace_ratio_mul _ _ _ _ (hre c A U hp0) (hre d Aₕ U hcU) (hre d A U hc0)
  have hU : c.selectedState Aₕ U = Z.trace⁻¹ • Z := by
    simpa only [activityOperators, hxU, ite_true] using selectedState_eq_checkerboardInsertion c x hx Aₕ U hcU
  have hB : c.selectedState Aₕ B = Z'.trace⁻¹ • Z' := by
    simpa only [activityOperators, hxB, ite_true] using selectedState_eq_checkerboardInsertion c x hx Aₕ B hcB
  have hCoord (j : c.SelectedEdge → FrontierTracelessBasis.Direction D) :
      checkerboardCoordinate c j (c.selectedState Aₕ U - c.selectedState Aₕ B) =
        (z : ℂ)⁻¹ * (checkerboardCoordinate c j δ -
          δ.trace * checkerboardCoordinate c j (Z'.trace⁻¹ • Z')) := by
    rw [hU, hB]
    have hzU : Z.trace ≠ 0 := by rw [hzC]; exact Complex.ofReal_ne_zero.mpr hz
    have hproj := deletion_projected_difference X (Matrix.traceLinearMap _ ℂ ℂ)
      (checkerboardCoordinate c j) T T' hzU hzC'
    simpa only [deletionNormalize, Matrix.traceLinearMap_apply, smul_eq_mul, ← hzC] using hproj
  rw [Cut.observedErrorAt, hTilt]
  simp_rw [← Complex.normSq_eq_norm_sq]
  change (_ * (z / z₀)) * (∑ j, Complex.normSq
    (checkerboardCoordinate c j (c.selectedState Aₕ U - c.selectedState Aₕ B))) = _
  simp_rw [hCoord, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← Finset.mul_sum]
  field_simp [hz, hz₀]

set_option maxHeartbeats 1200000 in
/-- The finite average over uniform sharp histories, integrated on the
original Gaussian samples, satisfies the same signed deletion identity. -/
theorem gaussianCheckerboard_signedDeletion_mean (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hD : D ≠ 0) (hp : 1 < p) (H U B : Finset V) (hxU : x ∈ U) (hxB : x ∈ B) :
    let μ := gaussianGraphLaw G D p
    let left (A : SiteRows G D p) (h : H → Fin p) :=
      bornTiltWeight A H (U \ c.removed) h * c.observedErrorAt (bornDefectRows A H h) B U
    let right (A : SiteRows G D p) (h : H → Fin p) :=
      let d := c.fullDeletion x
      let Aₕ := bornDefectRows A H h
      let X := checkerboardInsertion c x hx (activeGram Aₕ x)
      let T := d.cutState Aₕ U
      let T' := d.cutState Aₕ B
      let Z' := X T'
      let z := (X T).trace.re
      let z₀ := (checkerboardInsertion c x hx (activeGram A x) (d.cutState A U)).trace.re
      let δ := X (T - T')
      bornTiltWeight A H (U \ d.removed) h / (z * z₀) *
        ∑ j : c.SelectedEdge → FrontierTracelessBasis.Direction D,
          Complex.normSq (checkerboardCoordinate c j δ -
            δ.trace * checkerboardCoordinate c j (Z'.trace⁻¹ • Z'))
    (∑ h : H → Fin p, ∫ a, left (gaussianGraphRows a) h ∂μ) / (p : ℝ) ^ H.card =
      (∑ h : H → Fin p, ∫ a, right (gaussianGraphRows a) h ∂μ) / (p : ℝ) ^ H.card := by
  intro μ left right
  apply congrArg (· / (p : ℝ) ^ H.card)
  refine Finset.sum_congr rfl fun h _ ↦ integral_congr_ae ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp,
    gaussianGraph_bornDefect_ae_pos (G := G) hD (by omega) H h] with a hA hH
  let A := gaussianGraphRows a
  let Aₕ := bornDefectRows A H h
  have hTrace (d : Cut G) (C : SiteRows G D p) (W : Finset V) (hC : 0 < partialContraction C W) :
      (d.cutGram C W).trace ≠ 0 := Cut.cutGram_trace_ne_zero_of_partialContraction_pos C W hC d
  exact checkerboard_signedDeletion c x hx hD A H U B h hxU hxB
    (hTrace c Aₕ U (hH U)) (hTrace c Aₕ B (hH B)) (hTrace c A U (hA U))
    (hTrace (c.fullDeletion x) Aₕ U (hH U)) (hTrace (c.fullDeletion x) Aₕ B (hH B))
    (hTrace (c.fullDeletion x) A U (hA U))

/-- For a sharp binary history the trace-one effect and the copied
physical-row construction give exactly the same partial contraction. -/
theorem contraction_sharp_eq_bornDefect (A : SiteRows G D 2)
    (H U : Finset V) (h : H → Fin 2) :
    contraction A 0 (history H h) U = partialContraction (bornDefectRows A H h) U := by
  have hM : weightedOperators A (effectWeight 0 (history H h)) U =
      activityOperators (bornDefectRows A H h) U := by
    funext v
    by_cases hvU : v ∈ U
    · simp only [weightedOperators, activityOperators, hvU, ite_true]
      ext i j
      by_cases hvH : v ∈ H
      · rw [bornDefectRows_gram (by decide : 2 ≠ 0) A H h ⟨v, hvH⟩ i j]
        rw [weightedGram, Matrix.of_apply, Finset.sum_eq_single (h ⟨v, hvH⟩)]
        · simp [effectWeight, history, hvH, flipWeight]
        · intro a _ ha
          simp [effectWeight, history, hvH, flipWeight, ha.symm]
        · simp
      · simp only [weightedGram, activeGram, bornDefectRows, dite_eq_right hvH,
          Matrix.of_apply, history, effectWeight, Option.elim_none, ← Finset.mul_sum]
        norm_num
    · simp [weightedOperators, activityOperators, hvU]
  rw [contraction, contractWeights, normalizedContraction, partialContraction, hM]

/-- The true sharp binary prefix distribution is the tilt divided by
the number of uniform histories, on the full graph. -/
theorem historyProbability_sharp_eq_bornHistoryMass (A : SiteRows G D 2) (hD : D ≠ 0)
    (H : Finset V) (h : H → Fin 2) :
    historyProbability A 0 H h = bornHistoryMass A H Finset.univ h := by
  rw [historyProbability_eq_contraction A (by norm_num) (by norm_num) hD,
    contraction_sharp_eq_bornDefect, contraction_empty_history, bornHistoryMass, bornTiltWeight,
    div_div, mul_comm ((2 : ℝ) ^ H.card)]
  rfl

/-- The sharp binary Born weight in the checkerboard identity agrees with
the weight of the actual one-step conditional-report comparison. -/
theorem sharp_binary_weighted_conditionalReport_difference (A : SiteRows G D 2) (hD : D ≠ 0)
    (H : Finset V) (h : H → Fin 2) (v : V) (a : Fin 2) (B : Finset V)
    (hFull : 0 < contraction A 0 (history H h) Finset.univ)
    (hLocal : 0 < contraction A 0 (history H h) B)
    (hEmpty : 0 < contraction A 0 (fun _ ↦ none) Finset.univ) :
    let f := contraction A 0 (history H h)
    let g := contraction A 0 (extendReport (history H h) v a)
    bornHistoryMass A H Finset.univ h *
      |conditionalReport A 0 (history H h) Finset.univ v a - conditionalReport A 0 (history H h) B v a| =
      |g Finset.univ * f B - f Finset.univ * g B| /
        ((2 : ℝ) ^ (H.card + 1) * contraction A 0 (fun _ ↦ none) Finset.univ * f B) := by
  rw [← historyProbability_sharp_eq_bornHistoryMass A hD H h]
  exact weighted_conditionalReport_difference A (by norm_num) (by norm_num) hD H h v a B hFull hLocal hEmpty

end

end PEPSProofs.ReadoutBorn
