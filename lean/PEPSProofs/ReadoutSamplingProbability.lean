import PEPSProofs.ReadoutSampling

/-! Turn true-history step estimates into an input probability bound for
the actual sequential noisy Born sampler. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (transcript finiteTV)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- Under the original Gaussian law, a sum of mean step errors of at most
`ε * η` guarantees transcript TV at most `ε` except with probability `η`. -/
theorem orderedReadout_bad_measure_le {k D R : ℕ} {q ε η : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1 / 2) (hD : D ≠ 0) (hε : 0 < ε)
    (e : Fin k ↪ TorusVertex L L)
    (hbudget : ∑ i : Fin k, torusStepError D q (reportedSites (orderedPrefix e i)) (e i) R ≤ ε * η) :
    let G := torusGraph L L
    (gaussianGraphLaw G D 2).real {x |
      ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e)
        (transcript (orderedReadoutKernel (gaussianGraphRows x) q e (fun i ↦ torusPrefixBall (e i) R)) k)} ≤ η := by
  intro G
  let μ := gaussianGraphLaw G D 2
  let H (i : Fin k) := reportedSites (orderedPrefix e i)
  let B (i : Fin k) := torusPrefixBall (e i) R
  let f (i : Fin k) (x : gaussianGraphSamples G D 2) := stepError (gaussianGraphRows x) q (H i) (B i) (e i)
  let F (x : gaussianGraphSamples G D 2) := ∑ i, f i x
  have hq₂ : q < 1 := by linarith
  have hpos := gaussianGraph_contraction_ae_pos (G := G) hq hq₂ hD
  have hnonneg (i : Fin k) : 0 ≤ᵐ[μ] f i := by
    filter_upwards [hpos] with x hx
    unfold f stepError totalVariation
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
    rw [historyProbability_eq_contraction _ hq.le hq₂.le hD]
    exact div_nonneg (hx _ _).le (mul_nonneg (by positivity) (hx _ _).le)
  have hint (i : Fin k) : Integrable (f i) μ := by
    apply (integrable_const (1 - 2 * q)).mono_nonneg
      (deletionStepError_measurable hq.le hq₂.le hD (H i) (B i) (e i)).aestronglyMeasurable (hnonneg i)
    filter_upwards [hpos] with x hx
    exact stepError_le_flip_pointwise (gaussianGraphRows x) hq.le hq₁ hD (H i) (B i) _ (orderedPrefix_fresh e i) hx
  have hFint : Integrable F μ := integrable_finsetSum _ fun i _ ↦ hint i
  have hF0 : 0 ≤ᵐ[μ] F := by
    filter_upwards [ae_all_iff.mpr hnonneg] with x hx
    exact Finset.sum_nonneg fun i _ ↦ hx i
  have hmean : (∫ x, F x ∂μ) ≤ ε * η := by
    rw [show F = fun x ↦ ∑ i, f i x by rfl, integral_finsetSum _ (fun i _ ↦ hint i)]
    exact hbudget
  have hMarkov := (mul_meas_ge_le_integral_of_nonneg hF0 hFint ε).trans hmean
  refine (le_trans (b := μ.real {x | ε ≤ F x}) ?_ (le_of_mul_le_mul_left hMarkov hε))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hpos] with x hx hxBad
  exact (lt_of_lt_of_le hxBad
    (orderedReadout_tv_le (gaussianGraphRows x) hq.le hq₂.le hD e B (fun r ↦ hx r _))).le

end PEPSProofs.ReadoutBorn
