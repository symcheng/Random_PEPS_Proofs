import PEPSProofs.CheckerboardWardScalar
import PEPSProofs.CheckerboardStartingHaar

/-! The measured root costs one in the endpoint Haar product.
A single realization acts on the observed energy and preserves the
scalar score, including both traces in the angular denominator. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

open FrontierHaar
open CheckerboardStar (endpointHaar startingHaarBound spectators haar physicalRows rows)

def cbWardSpectatorFactor (c : Cut G) (black : V → Bool) (x : V) :=
  ∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)

theorem cbWard_spectator_price (c : Cut G) (black : V → Bool) (x : V) (hx : x ∈ c.selectedEndpoints)
    (hb : black x = true) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (P : CBStart c black) :
    boundaryFactor (cbStartList P) = cbWardSpectatorFactor c black x := by
  have he : (endpointHaar c black x : ℝ) = 1 := by
    norm_num [endpointHaar, hb, ho, ht, haar, physicalRows, rows]
  have hp := cbStart_price P
  have hf := Finset.mul_prod_erase c.selectedEndpoints (fun y ↦ (endpointHaar c black y : ℝ)) hx
  rw [he, one_mul] at hf
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  exact hp.trans (congrArg (4 * ·) hf.symm)

variable {p : ℕ}

theorem cbWard_inserted_rotate {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) (hu : x ∈ U) (v : c.Remaining) (hv : v.val ∈ U)
    [DecidableEq (c.EndpointRows v D p)] (W : unitaryGroup (c.EndpointRows v D p) ℂ) :
    (checkerboardInserted c x hx (c.rotatedEndpointRows v W.val A) U).trace.re =
      (checkerboardInserted c x hx A U).trace.re := by
  simp only [checkerboardInserted, activeInsertion_trace_real_ratio c x hx _ U hu,
    c.cutGram_trace_rotatedEndpointRows A U v hv W,
    c.childCutGram_trace_rotatedEndpointRows (c.fullDeletion x) x hx rfl A U v hv W]

theorem cbWard_scalar_rotate (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hu : x ∈ U) (hb : x ∈ B) (θ : ℝ) (h : H → Fin p)
    (v : c.AugmentedSite c.selectedEndpoints) (hv : v.val.val ∈ U) (hv' : v.val.val ∈ B)
    (L : c.EndpointUnitaries c.selectedEndpoints 6 p)
    (hw : ∀ A : SiteRows G 6 p, bornDefectRows (c.rotatedEndpointRows v.val (L v).val A) H h =
      c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h)) (z : gaussianGraphSamples G 6 p) :
    cbWardScalarScore c x hx H U B θ h (c.rotateGraphEndpoint v.val (L v) z) =
      cbWardScalarScore c x hx H U B θ h z := by
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  have hweight : bornTiltWeight (c.rotatedEndpointRows v.val (L v).val A) H (U \ d.removed) h =
      bornTiltWeight A H (U \ d.removed) h := by
    rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (by decide : 6 ≠ 0) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (by decide : 6 ≠ 0) d, hw,
      c.childCutGram_trace_rotatedEndpointRows d x hx rfl _ U v.val hv (L v),
      c.childCutGram_trace_rotatedEndpointRows d x hx rfl _ U v.val hv (L v)]
  simp only [cbWardScalarScore, cbWardDenom, cbWardReference, cbWardTrace,
    c.rotateGraphEndpoint_rows v.val (L v), hw, cbWard_inserted_rotate c x hx _ U hu v.val hv (L v),
    cbWard_inserted_rotate c x hx _ B hb v.val hv' (L v)]
  rw [hweight]

set_option maxHeartbeats 1000000 in
theorem cbWard_weighted_haar {D : ℕ} [NeZero D] {hD : 1 < D} {hp : 2 ≤ p}
    (c : Cut G) (black : V → Bool) (P : CBStartRowsAt hD c black hp)
    (H B : Finset V) (hH : ∀ v ∈ H, black v = true) (hB : c.selectedEndpoints ⊆ B) (h : H → Fin p)
    (w : gaussianGraphSamples G D p → ℝ) (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    (hi : Integrable w (gaussianGraphLaw G D p))
    (hinv : ∀ (v : c.AugmentedSite c.selectedEndpoints) (L : c.EndpointUnitaries c.selectedEndpoints D p),
      (∀ A : SiteRows G D p, bornDefectRows (c.rotatedEndpointRows v.val (L v).val A) H h =
        c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h)) →
      ∀ z, w (c.rotateGraphEndpoint v.val (L v) z) = w z) :
    let μ := gaussianGraphLaw G D p
    Integrable (fun z ↦ w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B) μ ∧
    (∫ z, w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B ∂μ) ≤
      boundaryFactor (cbStartList P) * ∫ z, w z ∂μ := by
  classical
  intro μ
  let X := fun z : gaussianGraphSamples G D p ↦
    cbStartCompressed P (bornDefectRows (gaussianGraphRows z) H h) B
  let f := fun z ↦ w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B
  have hf : Measurable f := by
    refine hw.mul ?_
    unfold Cut.observedProfileEnergy
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2).measurable.comp
      (measurable_bornDefect_selectedState c H B h)
  have hσ : ∀ᵐ z ∂μ, (X z).PosSemidef ∧ (X z).trace = 1 := by
    filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D)
      (by omega : p ≠ 0) H h] with z hz
    exact cbStart_compressed_state P _ B hB (hz B)
  refine Cut.weighted_haar_of_measurePreserving μ _ X w f (cbStart_compressed_measurable P H B h)
    hw hw₀ hi hf (hσ.mono fun _ hz ↦ hz.1) (hσ.mono fun _ hz ↦ hz.2) ?_
  intro Q
  obtain ⟨W, rfl⟩ := cbStartQ_surjective P Q
  let L := cbStartLift P W
  have hW (v : c.AugmentedSite c.selectedEndpoints) (A : SiteRows G D p) :
      bornDefectRows (c.rotatedEndpointRows v.val (L v).val A) H h =
        c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h) :=
    checkerboard_starting_commute c v.val H h (L v).val
      (fun hv ↦ (P v).repeatRows (hH _ hv) (W v).val) A
  obtain ⟨R, hR, -, hInv, hc⟩ := checkerboardFamilyRotation_invariant c c.selectedEndpoints H h L L hW
  refine ⟨R, hR, fun z ↦ ?_⟩
  have hwR : w (R z) = w z := hInv w (fun v ↦ hinv v L (hW v)) z
  unfold f
  rw [hwR]
  apply congrArg (w z * ·)
  symm
  apply cbStart_rotated_energy P W _ _ B hB
  have hState := (hc B hB z).2.2.2
  let J := (1 : Matrix (c.ExteriorLabels c.selectedEndpoints D) (c.ExteriorLabels c.selectedEndpoints D) ℂ)
  have hj : Jᴴ * J = 1 := by simp [J]
  unfold cbStartDensity
  rw [hState]
  exact Matrix.partialTraceRight_kronecker_conj_of_right_isometry (cbStartRotation P W) J hj _

set_option maxHeartbeats 1000000 in
theorem cbWard_scalar_haar {hp : 2 ≤ p} (c : Cut G) (black : V → Bool) (P : CBStartRows c black hp)
    (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hH : ∀ v ∈ H, black v = true) (hu : x ∈ U) (hb : x ∈ B)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) (θ : ℝ) (h : H → Fin p)
    (hi : Integrable (cbWardScalarScore c x hx H U B θ h) (gaussianGraphLaw G 6 p)) :
    let μ := gaussianGraphLaw G 6 p
    let w := cbWardScalarScore c x hx H U B θ h
    Integrable (fun z ↦ w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B) μ ∧
    (∫ z, w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B ∂μ) ≤
      boundaryFactor (cbStartList P) * ∫ z, w z ∂μ := by
  obtain ⟨hw, hw₀⟩ := cbWard_scalar_score c x hx H U B hu hb θ h
  exact cbWard_weighted_haar c black P H B hH hB h _ hw hw₀ hi
    (fun v L ↦ cbWard_scalar_rotate c x hx H U B hu hb θ h v (hU v.property) (hB v.property) L)

theorem cbWard_scalar_reduction (hp : 2 ≤ p) (c : Cut G) (black : V → Bool) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (H U B : Finset V) (hm : x ∈ H) (hH : ∀ v ∈ H, black v = true)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) :
    CheckerboardWardProbeReduction c x hx H U B hm false (cbWardSpectatorFactor c black x) p := by
  have hu := hU hsel
  have hb := hB hsel
  refine cbWard_from_root hp c x hx H U B hm false _ (cbWardScalarScore c x hx H U B)
    (cbWard_scalar_score c x hx H U B hu hb)
    (fun _ hθ h ↦ cbWard_scalar_at_root hp c x hx ho ht H U B hm hu hb hθ h) ?_
  intro θ _ hi
  let P := checkerboardStartingPlanRows hp c black
  let Q := checkerboardStartingPlan c black
  have hle : boundaryFactor (cbStartList P) ≤ boundaryFactor (cbStartList Q) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
    exact (cbStart_price_le P).trans_eq (cbStart_price Q).symm
  rw [← cbWard_spectator_price c black x hsel (hH _ hm) ho ht Q, cbWardMass, cbWardMass,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [integral_congr_ae (cbWard_scalar_factor hp c x hx H U B hu hb θ h), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 6)
  exact (cbWard_scalar_haar c black P x hx H U B hH hu hb hU hB θ h (hi h)).2.trans
    (mul_le_mul_of_nonneg_right hle (integral_nonneg (cbWard_scalar_score c x hx H U B hu hb θ h).2))

end PEPSProofs.ReadoutBorn
