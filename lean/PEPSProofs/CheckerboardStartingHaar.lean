import PEPSProofs.CheckerboardStartingReadout
import PEPSProofs.CheckerboardProjectionMean
import PEPSProofs.CheckerboardFrontierMargin
import PEPSProofs.FrontierContactHaar

/-! The initial Haar bound for every selected cut, under the actual
normalized history weight (main.tex, lines 10076–10098). -/

open Matrix MeasureTheory
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierFive.Cut (haarListOfFn)
open FrontierHaar FrontierTracelessBasis
open CheckerboardStar (endpointHaar startingHaarBound)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {c : Cut G} {black : V → Bool} {p : ℕ} {hp : 2 ≤ p}
variable {D : ℕ} [NeZero D] {hD : 1 < D}
local notation "Sites" => c.AugmentedSite c.selectedEndpoints
local notation "Rows" => c.FamilyRows c.selectedEndpoints D p

theorem cbStart_density_measurable (hp : 2 ≤ p) (c : Cut G) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ cbStartDensity c (gaussianGraphRows z) U) := by
  let e := c.cutBoundaryIndexAt (D := D) p hp
  have hm := c.measurable_cutBoundaryDensityAt (D := D) p hp U
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have h := (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp hm)
  have he (z : gaussianGraphSamples G D p) :
      cbStartDensity c (gaussianGraphRows z) U i j =
        c.cutBoundaryDensityAt p hp (gaussianGraphRows z) U (e i) (e j) := by
    change _ = cbStartDensity c _ U (e.symm (e i)) (e.symm (e j))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  simp_rw [he]
  exact h

theorem cbStart_compressed_measurable (P : CBStartRowsAt hD c black hp) (H U : Finset V) (h : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      cbStartCompressed P (bornDefectRows (gaussianGraphRows z) H h) U) := by
  have hm := measurable_bornDefect_of_rows (fun A ↦ cbStartDensity c A U) H h
    (cbStart_density_measurable (D := D) hp c U)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  let e := (cbStartIndex P).symm
  simp only [cbStartCompressed, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun d _ ↦ (measurable_pi_apply (e (j, d))).comp
    ((measurable_pi_apply (e (i, d))).comp hm)

theorem cbStart_compressed_state (P : CBStartRowsAt hD c black hp) (A : SiteRows G D p)
    (U : Finset V) (hU : c.selectedEndpoints ⊆ U) (hpos : 0 < partialContraction A U) :
    (cbStartCompressed P A U).PosSemidef ∧ (cbStartCompressed P A U).trace = 1 := by
  have h := Cut.cutGram_trace_ne_zero_of_partialContraction_pos A U hpos c
  unfold cbStartCompressed cbStartDensity Cut.groupedDensity
  constructor
  · exact ((((c.augmentedState_posSemidef A U c.selectedEndpoints).submatrix
      (c.augmentedRegisterEquiv c.selectedEndpoints).symm).partialTraceRight).submatrix
        (cbStartIndex P).symm).partialTraceRight
  · rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv,
      Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv, c.augmentedState_trace A U _ hU h]

theorem cbStart_profile_integral (P : CBStartRowsAt hD c black hp) (H : Finset V) (h : H → Fin p)
    (hH : ∀ v ∈ H, black v = true) (U : Finset V) (hU : c.selectedEndpoints ⊆ U) :
    let μ := gaussianGraphLaw G D p
    let f := fun z : gaussianGraphSamples G D p ↦
      bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ c.removed) h *
        c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) U
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ boundaryFactor (cbStartList P) := by
  intro μ f
  let T := Finset.univ \ c.removed
  let w := fun z : gaussianGraphSamples G D p ↦ bornTiltWeight (gaussianGraphRows z) H T h
  let X := fun z : gaussianGraphSamples G D p ↦
    cbStartCompressed P (bornDefectRows (gaussianGraphRows z) H h) U
  obtain ⟨hi, hm⟩ := gaussianGraph_bornTiltWeight_integral (G := G) (NeZero.ne D)
    hp H T h
  have hw : Measurable w := measurable_gaussianGraph_bornTiltWeight H T h
  have hf : Measurable f := by
    refine hw.mul ?_
    unfold Cut.observedProfileEnergy
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2).measurable.comp
      (measurable_bornDefect_selectedState c H U h)
  have hσ : ∀ᵐ z ∂μ, (X z).PosSemidef ∧ (X z).trace = 1 := by
    filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D)
      (by omega : p ≠ 0) H h] with z hz
    exact cbStart_compressed_state P _ U hU (hz U)
  suffices Integrable f μ ∧ (∫ z, f z ∂μ) ≤ boundaryFactor (cbStartList P) * ∫ z, w z ∂μ by
    rwa [show (∫ z, w z ∂μ) = 1 from hm, mul_one] at this
  apply Cut.weighted_haar_of_measurePreserving μ _ X w f (cbStart_compressed_measurable P H U h)
    hw (fun _ ↦ bornTiltWeight_nonneg _ _ _ _) hi hf
    (hσ.mono fun _ hx ↦ hx.1) (hσ.mono fun _ hx ↦ hx.2)
  intro Q
  obtain ⟨R, hR, _, hEq⟩ := cbStart_realization P Q H h hH U hU
  exact ⟨R, hR, fun z ↦ (congrArg₂ (· * ·) (hEq z).1 (hEq z).2).symm⟩

omit [NeZero D] in
theorem cbStart_error_le (c : Cut G) (A : SiteRows G D p) (U B : Finset V) :
    c.observedErrorAt A B U ≤ 2 * c.observedProfileEnergy A U + 2 * c.observedProfileEnergy A B := by
  simp only [Cut.observedErrorAt, Cut.observedProfileEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.sub_mul, Matrix.trace_sub]
  generalize (c.selectedState A U * c.selectedProduct j).trace = x
  generalize (c.selectedState A B * c.selectedProduct j).trace = y
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

/-- The same normalized prefix weight is used in both network bounds. -/
theorem cbStart_error_integral (P : CBStartRowsAt hD c black hp) (H : Finset V) (h : H → Fin p)
    (hH : ∀ v ∈ H, black v = true) (B : Finset V) (hB : c.selectedEndpoints ⊆ B) :
    (∫ z, bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ c.removed) h *
      c.observedErrorAt (bornDefectRows (gaussianGraphRows z) H h) B Finset.univ
        ∂gaussianGraphLaw G D p) ≤ 4 * boundaryFactor (cbStartList P) := by
  let : NeZero p := ⟨by omega⟩
  let μ := gaussianGraphLaw G D p
  let w := fun z : gaussianGraphSamples G D p ↦
    bornTiltWeight (gaussianGraphRows z) H (Finset.univ \ c.removed) h
  let f (U : Finset V) (z : gaussianGraphSamples G D p) :=
    w z * c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) U
  obtain ⟨hF, hFle⟩ := cbStart_profile_integral P H h hH Finset.univ (Finset.subset_univ _)
  obtain ⟨hG, hGle⟩ := cbStart_profile_integral P H h hH B hB
  have hi := checkerboard_tilted_observed_integrable (NeZero.ne D) hp
    c H h B Finset.univ
  calc
    _ ≤ ∫ z, (2 * f Finset.univ z + 2 * f B z) ∂μ := by
      refine integral_mono hi ((hF.const_mul _).add (hG.const_mul _)) fun z ↦ ?_
      have he := mul_le_mul_of_nonneg_left
        (cbStart_error_le c (bornDefectRows (gaussianGraphRows z) H h) Finset.univ B)
        (bornTiltWeight_nonneg (gaussianGraphRows z) H (Finset.univ \ c.removed) h)
      simpa only [f, w, mul_add, mul_left_comm (bornTiltWeight _ _ _ _) 2] using he
    _ ≤ _ := by
      rw [integral_add (hF.const_mul _) (hG.const_mul _), integral_const_mul, integral_const_mul]
      change 2 * (∫ z, f Finset.univ z ∂μ) + 2 * (∫ z, f B z ∂μ) ≤ _
      exact (add_le_add (mul_le_mul_of_nonneg_left hFle (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hGle (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)

/-- Average over all histories before making any comparison of prices. -/
theorem cbStart_mean (P : CBStartRowsAt hD c black hp) (H : Finset V)
    (hH : ∀ v ∈ H, black v = true) (B : Finset V) (hB : c.selectedEndpoints ⊆ B) :
    checkerboardCutMean D c H Finset.univ B p ≤ 4 * boundaryFactor (cbStartList P) := by
  have hpos : 0 < p := by omega
  unfold checkerboardCutMean
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Finset.sum_le_sum fun h _ ↦ cbStart_error_integral P H h hH B hB).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_comm]

/-- Initial bound in the distance induction. There is one endpoint
factor per selected site. The bound holds at every admissible depth. -/
theorem checkerboard_starting_haar_rows (hp : 2 ≤ p) (c : Cut G) (black : V → Bool)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true)
    (B : Finset V) {k : ℕ} (hk : c.FrontierWithin B k) :
    checkerboardCutMean 6 c H Finset.univ B p ≤ startingHaarBound c black := by
  have hB : c.selectedEndpoints ⊆ B := fun v hv ↦
    hk.root_mem (c.selectedEndpoints_profile_pos v hv)
  let P := checkerboardStartingPlanRows hp c black
  exact (cbStart_mean P H hH B hB).trans (cbStart_price_le P)

theorem checkerboard_starting_haar (c : Cut G) (black : V → Bool)
    (H : Finset V) (hH : ∀ v ∈ H, black v = true)
    (B : Finset V) {k : ℕ} (hk : c.FrontierWithin B k) :
    checkerboardCutMean 6 c H Finset.univ B 2 ≤ startingHaarBound c black := by
  exact checkerboard_starting_haar_rows (p := 2) le_rfl c black H hH B hk

end PEPSProofs.ReadoutBorn
