import PEPSProofs.CheckerboardScaledTrace
import PEPSProofs.CheckerboardScaledRotation
import PEPSProofs.CheckerboardWardSpectator

/-! Joint Haar average of the normalized positive output in the second
bound of fd:eq:checker6AB. The measured set specifies the retained
rows exactly, including all physical rows of an unmeasured black site. -/

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)
open FrontierHaar (boundaryFactor)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

theorem trace_rotate (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p)
    (v : c.AugmentedSite c.selectedEndpoints) (hv : v.val.val ∈ U) (hv' : v.val.val ∈ B)
    (L : c.EndpointUnitaries c.selectedEndpoints D p)
    (hw : ∀ A : SiteRows G D p, bornDefectRows (c.rotatedEndpointRows v.val (L v).val A) H h =
      c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h)) (z : gaussianGraphSamples G D p) :
    traceScore c x hx H U B h (c.rotateGraphEndpoint v.val (L v) z) =
      traceScore c x hx H U B h z := by
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  have hweight : bornTiltWeight (c.rotatedEndpointRows v.val (L v).val A) H (U \ d.removed) h =
      bornTiltWeight A H (U \ d.removed) h := by
    rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d, hw,
      c.childCutGram_trace_rotatedEndpointRows d x hx rfl _ U v.val hv (L v),
      c.childCutGram_trace_rotatedEndpointRows d x hx rfl _ U v.val hv (L v)]
  have hr (T) (ht : x ∈ T) (hs : v.val.val ∈ T) (M : SiteRows G D p) :=
    cbWard_inserted_rotate c x hx M T ht v.val hs (L v)
  simp only [traceScore, checkerboardLocalSquares, c.rotateGraphEndpoint_rows v.val (L v), hw]
  change bornTiltWeight _ H (U \ d.removed) h /
    ((checkerboardInserted c x hx (c.rotatedEndpointRows v.val (L v).val (bornDefectRows A H h)) U).trace.re *
      (checkerboardInserted c x hx (c.rotatedEndpointRows v.val (L v).val A) U).trace.re) * _ = _
  rw [hweight, hr U hu hv, hr U hu hv, hr B hb hv']
  rfl

theorem trace_factor [NeZero p] (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G D p, checkerboardLocalScore D c x hx H U B p cbScalar h z =
      traceScore c x hx H U B h z *
        c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B := by
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hr
  let A := gaussianGraphRows z
  let R := bornDefectRows A H h
  let Z := checkerboardInserted c x hx R B
  have hz : Z.trace⁻¹ • Z = c.selectedState R B := cbWard_scalar_state c x hx R B hb (hr B)
  rw [checkerboardLocalScore, checkerboard_scalar_factor c x hx A H U B h hu hb]
  refine congrArg (traceScore c x hx H U B h z * ·) ?_
  rw [hz, Cut.observedProfileEnergy]
  exact sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _

theorem trace_haar [NeZero p] (hD : 7 ≤ D) (hp : 3 ≤ p) (hs : x ∈ c.selectedEndpoints)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) (h : H → Fin p) :
    let μ := gaussianGraphLaw G D p
    (∫ z, checkerboardLocalScore D c x hx H U B p cbScalar h z ∂μ) ≤
      boundaryFactor (startList c (fun v ↦ decide (v ∈ H)) hD hp) *
        ∫ z, traceScore c x hx H U B h z ∂μ := by
  intro μ
  let black v := decide (v ∈ H)
  let P := checkerboardStartingPlanAt (by omega : 1 < D) (by omega : 2 ≤ p) c black
  have hu := hU hs
  have hb := hB hs
  obtain ⟨hw, hn⟩ := trace_measurable (D := D) c x hx H U B h hu hb
  have hi := trace_integrable c x hx H U B hD (by omega : 1 < p) hs hu hb h
  rw [integral_congr_ae (trace_factor c x hx H U B hu hb h), ← plan_list hD hp c black P]
  exact (cbWard_weighted_haar c black P H B (fun _ h' ↦ decide_eq_true h') hB h _ hw hn hi
    (fun v L ↦ trace_rotate c x hx H U B hu hb h v (hU v.property) (hB v.property) L)).2

theorem scalar_history [NeZero p] (hD : 7 ≤ D) (hp : 3 ≤ p) (hs : x ∈ c.selectedEndpoints)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) (h : H → Fin p) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (if x ∈ H then 1 else p) * D ^ (o + t)
    let k₀ := p * D ^ (o + t)
    let r := boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p))
    let μ := gaussianGraphLaw G D p
    (∫ z, checkerboardLocalScore D c x hx H U B p cbScalar h z ∂μ) ≤
      bornScalar D o k k₀ * (r * ∫ z, checkerboardInputScore c x hx H U B false h z ∂μ) := by
  intro o t k k₀ r μ
  have he : D ^ (o + t) = RowsAt c x D := by rw [add_comm, pow_add]
  have ha := trace_haar c x hx H U B hD hp hs hU hB h
  dsimp only at ha
  rw [split_measured c x hs H hD hp, mul_assoc, mul_left_comm] at ha
  have ht := trace_history c x hx H U B hD (by omega : 1 < p) hs (hU hs) (hB hs) h
  have hr : 0 ≤ r := FrontierHaar.boundaryFactor_nonneg _
  unfold k k₀
  rw [mul_left_comm, he]
  rw [show D ^ ((c.profile x).1 + (c.profile x).2) = RowsAt c x D from he] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left ht hr)

/-- The second bound of fd:eq:checker6AB, averaged over the actual
histories. This includes an empty spectator product. -/
theorem scalar_square (hD : 7 ≤ D) (hp : 3 ≤ p) (hs : x ∈ c.selectedEndpoints)
    (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := (if x ∈ H then 1 else p) * D ^ (o + t)
    let k₀ := p * D ^ (o + t)
    let r := boundaryFactor (checkerboardMixedHaarList c x H (by omega : 1 < D) (by omega : 2 ≤ p))
    checkerboardLocalMean D c x hx H U B p cbScalar ≤
      bornScalar D o k k₀ * (r * checkerboardInputMean D c x hx H U B p false) := by
  let : NeZero p := ⟨by omega⟩
  dsimp only [checkerboardLocalMean, checkerboardInputMean]
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun h _ ↦ scalar_history c x hx H U B hD hp hs hU hB h) (by positivity)

end PEPSProofs.ReadoutBorn.CheckerboardScale
