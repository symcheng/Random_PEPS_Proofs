import PEPSProofs.ReadoutDeletionSupport

/-! Sum the true-history and binary-report averages of the resummed
support contributions. -/

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem deletionConditionalReport_measurable (q : ℝ) (h : V → Option (Fin 2))
    (U : Finset V) (v : V) (a : Fin 2) :
    Measurable (fun x : gaussianGraphSamples G D 2 ↦ conditionalReport (gaussianGraphRows x) q h U v a) := by
  exact measurable_const.ite (deletionContraction_measurable q h U (measurableSet_singleton 0))
    ((deletionContraction_measurable q (extendReport h v a) U).div
      (measurable_const.mul (deletionContraction_measurable q h U)))

theorem deletionStepError_measurable {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0)
    (H B : Finset V) (v : V) :
    Measurable (fun x : gaussianGraphSamples G D 2 ↦ stepError (gaussianGraphRows x) q H B v) := by
  unfold stepError totalVariation
  refine Finset.measurable_fun_sum _ fun h _ ↦ ?_
  simp_rw [historyProbability_eq_contraction _ hq hq₁ hD]
  refine ((deletionContraction_measurable q (history H h) Finset.univ).div
    (measurable_const.mul (deletionContraction_measurable q (fun _ ↦ none) Finset.univ))).mul ?_
  exact (Finset.measurable_fun_sum _ fun a _ ↦ continuous_abs.measurable.comp
    ((deletionConditionalReport_measurable q (history H h) Finset.univ v a).sub
      (deletionConditionalReport_measurable q (history H h) B v a))).div_const _

private theorem deletionSharpContribution_nonneg (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a : Fin 2) :
    0 ≤ sharpExteriorContribution A q h B S v a := by
  unfold sharpExteriorContribution exteriorHistoryDensity
  exact mul_nonneg (abs_nonneg _) (mul_nonneg
    (div_nonneg (contraction_nonneg _ hq hq₁ _ _) (contraction_nonneg _ hq hq₁ _ _))
    (mul_nonneg
      (div_nonneg (contraction_nonneg _ hq hq₁ _ _) (contraction_nonneg _ hq hq₁ _ _))
      (div_nonneg (contraction_nonneg _ hq hq₁ _ _) (contraction_nonneg _ hq hq₁ _ _))))

private theorem deletionSharpContribution_measurable (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (v : V) (a : Fin 2) :
    Measurable (fun x : gaussianGraphSamples G D 2 ↦ sharpExteriorContribution (gaussianGraphRows x) q h B S v a) := by
  unfold sharpExteriorContribution exteriorHistoryDensity
  refine (continuous_abs.measurable.comp (sharpRootActivity_measurable q h B S v a)).mul ?_
  exact ((deletionContraction_measurable q h _).div (deletionContraction_measurable q (fun _ ↦ none) _)).mul
    (((deletionContraction_measurable q (fun _ ↦ none) _).div (deletionContraction_measurable q (fun _ ↦ none) _)).mul
      ((deletionContraction_measurable q h _).div (deletionContraction_measurable q h _)))

private theorem deletionStepError_le_pointwise (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1 / 2) (hD : D ≠ 0) (H B : Finset V) (v : V)
    (hv : v ∉ H) (hvB : v ∈ B)
    (hp : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A q h U) :
    stepError A q H B v ≤ ((1 - 2 * q) / (2 : ℝ) ^ (H.card + 2)) *
      ∑ h : H → Fin 2, ∑ a : Fin 2, ∑ S ∈ exteriorRootComponents G B v,
        sharpExteriorContribution A q (history H h) B S v a := by
  rw [stepError_eq_stepErrorFromActivities A hq.le (by linarith) hD H B v hvB hp,
    stepErrorFromActivities_eq_stepErrorFromResummation A hq.le (by linarith) hD]
  simp only [stepErrorFromResummation, Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hAct := resummedActivity_abs_over_denominator_le_sharp A hq₁.le (history H h) B v a
    (by simp [history, hv]) hp
  have hBound := div_le_div_of_nonneg_right hAct (show 0 ≤ (2 : ℝ) ^ (H.card + 2) by positivity)
  convert hBound using 1 <;> simp only [pow_succ, div_div] <;> ring

/-- Summing over records exactly cancels the exterior density factor in
the activity estimate. All terms still use the original Gaussian input
and genuine noisy Born histories. -/
theorem readoutStep_integral_le_support_sum {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (hD : D ≠ 0) (H B : Finset V) (v : V) (hv : v ∉ H) (hvB : v ∈ B)
    (w : Finset V → ℝ) (hw : ∀ S ∈ exteriorRootComponents G B v, 0 ≤ w S)
    (hSupport : ∀ (h : H → Fin 2) (a : Fin 2) (S : Finset V), S ∈ exteriorRootComponents G B v →
      (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q (history H h) B S v a)
        ∂gaussianGraphLaw G D 2) ≤ ENNReal.ofReal (w S) *
        ∫⁻ x, deletionExteriorHistoryDensity q (history H h) S x ∂gaussianGraphLaw G D 2) :
    (∫ x, stepError (gaussianGraphRows x) q H B v ∂gaussianGraphLaw G D 2) ≤
      (1 - 2 * q) / 2 * ∑ S ∈ exteriorRootComponents G B v, w S := by
  let U := exteriorRootComponents G B v
  let μ := gaussianGraphLaw G D 2
  let P (h : H → Fin 2) (a : Fin 2) (S : Finset V) (x : gaussianGraphSamples G D 2) :=
    sharpExteriorContribution (gaussianGraphRows x) q (history H h) B S v a
  let E (h : H → Fin 2) (S : Finset V) :=
    ∫⁻ x, deletionExteriorHistoryDensity q (history H h) S x ∂μ
  let T (x : gaussianGraphSamples G D 2) := ∑ h : H → Fin 2, ∑ a : Fin 2, ∑ S ∈ U, ENNReal.ofReal (P h a S x)
  let c := (1 - 2 * q) / (2 : ℝ) ^ (H.card + 2)
  have hq₂ : q ≤ 1 := by linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hPm (h : H → Fin 2) (a : Fin 2) (S : Finset V) :
      Measurable (fun x ↦ ENNReal.ofReal (P h a S x)) :=
    (deletionSharpContribution_measurable q (history H h) B S v a).ennreal_ofReal
  have hTm : Measurable T :=
    Finset.measurable_fun_sum _ fun h _ ↦ Finset.measurable_fun_sum _ fun a _ ↦
      Finset.measurable_fun_sum _ fun S _ ↦ hPm h a S
  have hNN (x : gaussianGraphSamples G D 2) : 0 ≤ stepError (gaussianGraphRows x) q H B v := by
    unfold stepError totalVariation
    refine Finset.sum_nonneg fun h _ ↦ mul_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
    rw [historyProbability_eq_contraction _ hq.le hq₂ hD]
    exact div_nonneg (contraction_nonneg _ hq.le hq₂ _ _)
      (mul_nonneg (by positivity) (contraction_nonneg _ hq.le hq₂ _ _))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hNN)
    (deletionStepError_measurable hq.le hq₂ hD H B v).aestronglyMeasurable]
  have hL : (∫⁻ x, ENNReal.ofReal (stepError (gaussianGraphRows x) q H B v) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal c * T x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq (by linarith : q < 1) hD] with x hp
    apply (ENNReal.ofReal_le_ofReal (deletionStepError_le_pointwise _ hq hq₁ hD H B v hv hvB hp)).trans_eq
    rw [ENNReal.ofReal_mul hc]
    congr 1
    exact (ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun S _ ↦ deletionSharpContribution_nonneg _ hq.le hq₂ _ _ _ _ _)).trans
      (Finset.sum_congr rfl fun h _ ↦
        (ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun S _ ↦
          deletionSharpContribution_nonneg _ hq.le hq₂ _ _ _ _ _)).trans
          (Finset.sum_congr rfl fun a _ ↦ ENNReal.ofReal_sum_of_nonneg fun S _ ↦
            deletionSharpContribution_nonneg _ hq.le hq₂ _ _ _ _ _))
  rw [lintegral_const_mul _ hTm] at hL
  have hSum :
      (∫⁻ x, T x ∂μ) ≤ (∑ S ∈ U, ENNReal.ofReal (w S)) * (2 * ENNReal.ofReal ((2 : ℝ) ^ H.card)) := by
    unfold T
    simp only [lintegral_finsetSum U (fun S _ ↦ hPm _ _ S), lintegral_finsetSum _
      (fun a _ ↦ Finset.measurable_fun_sum _ fun S _ ↦ hPm _ a S),
      lintegral_finsetSum _ (fun h _ ↦ Finset.measurable_fun_sum _ fun a _ ↦
        Finset.measurable_fun_sum _ fun S _ ↦ hPm h a S)]
    calc
      _ ≤ ∑ h : H → Fin 2, ∑ a : Fin 2, ∑ S ∈ U, ENNReal.ofReal (w S) * E h S :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun S hS ↦ hSupport h a S hS
      _ = ∑ h : H → Fin 2, ∑ S ∈ U, ∑ a : Fin 2, ENNReal.ofReal (w S) * E h S := by
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ S ∈ U, ∑ h : H → Fin 2, ∑ a : Fin 2, ENNReal.ofReal (w S) * E h S := Finset.sum_comm
      _ = (∑ S ∈ U, ENNReal.ofReal (w S)) * (2 * ENNReal.ofReal ((2 : ℝ) ^ H.card)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [Fin.sum_univ_two, ← two_mul, ← Finset.mul_sum,
          show (∑ h : H → Fin 2, E h S) = _ from deletionExteriorHistoryDensity_sum_integrals hq.le hq₂ hD H S]
  have hFinal := hL.trans (mul_le_mul_of_nonneg_left hSum zero_le)
  have hEq : c * ((∑ S ∈ U, w S) * (2 * (2 : ℝ) ^ H.card)) =
      (1 - 2 * q) / 2 * ∑ S ∈ U, w S := by
    unfold c
    simp only [pow_succ]
    have htwo : (2 : ℝ) ^ H.card ≠ 0 := by positivity
    field_simp
  have hCoeff : ENNReal.ofReal c * ((∑ S ∈ U, ENNReal.ofReal (w S)) *
      (2 * ENNReal.ofReal ((2 : ℝ) ^ H.card))) =
      ENNReal.ofReal ((1 - 2 * q) / 2 * ∑ S ∈ U, w S) := by
    rw [← ENNReal.ofReal_sum_of_nonneg hw, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg hw), ← ENNReal.ofReal_mul hc, hEq]
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFinal.trans_eq hCoeff)
  have hRhs : 0 ≤ (1 - 2 * q) / 2 * ∑ S ∈ U, w S :=
    mul_nonneg (by linarith) (Finset.sum_nonneg hw)
  rw [ENNReal.toReal_ofReal hRhs] at hReal
  exact hReal

end PEPSProofs.ReadoutBorn
