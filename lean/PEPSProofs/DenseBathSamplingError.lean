import PEPSProofs.DenseBathDecay
import PEPSProofs.DenseBathNormApproximation
import PEPSProofs.BornSparseSamplingProbability

/-! The raw candidate prefix weight under a fixed true Born history.
All sites, including projected sites, can be restored outside the local ball. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

private theorem denseBath_prefixEstimate_log_integral_le
    (ν : Measure (gaussianGraphSamples (torusGraph L L) D p))
    (A : gaussianGraphSamples (torusGraph L L) D p → SquareTorusRows L D p)
    (hD : D ≠ 0) (hp : p ≠ 0) (hA : ∀ᵐ z ∂ν, ∀ U, 0 < partialContraction (A z) U)
    (hM : ∀ U, Measurable fun z ↦ partialContraction (A z) U)
    (r : ℕ) {B : ℝ}
    (hLocal : ∀ i : Fin (L * L),
      let E (z : gaussianGraphSamples (torusGraph L L) D p) :=
        |Real.log (torusLocalRatio (A z) i r) - Real.log (torusPrefixRatio (A z) i)|
      Integrable E ν ∧ (∫ z, E z ∂ν) ≤ (L * L : ℕ) * B) :
    let E (z : gaussianGraphSamples (torusGraph L L) D p) :=
      |Real.log (torusPrefixEstimate (A z) r) - Real.log (torusFullWeight (A z))|
    Integrable E ν ∧ (∫ z, E z ∂ν) ≤ ((L * L : ℕ) : ℝ) ^ 2 * B := by
  intro E
  let T (i : Fin (L * L)) (z : gaussianGraphSamples (torusGraph L L) D p) :=
    |Real.log (torusLocalRatio (A z) i r) - Real.log (torusPrefixRatio (A z) i)|
  have hScale : 0 < torusWeightScale L D p := by
    unfold torusWeightScale
    positivity
  have hSum : Integrable (fun z ↦ ∑ i, T i z) ν := integrable_finsetSum _ fun i _ ↦ (hLocal i).1
  have hDom : ∀ᵐ z ∂ν, E z ≤ ∑ i, T i z := by
    filter_upwards [hA] with z hz
    by_cases hcut : useLocalPrefix L r = true
    · have hpfx (i : Fin (L * L)) : 0 < torusPrefixRatio (A z) i := div_pos (hz _) (hz _)
      have hloc (i : Fin (L * L)) : 0 < torusLocalRatio (A z) i r := div_pos (hz _) (hz _)
      dsimp only [E, T]
      rw [torusPrefixEstimate, ite_eq_left hcut,
        ← torusPrefix_telescopes (A z) hD (fun U ↦ (hz U).ne'),
        Real.log_mul hScale.ne' (Finset.prod_pos fun i _ ↦ hloc i).ne',
        Real.log_mul hScale.ne' (Finset.prod_pos fun i _ ↦ hpfx i).ne',
        Real.log_prod (fun i _ ↦ (hloc i).ne'), Real.log_prod (fun i _ ↦ (hpfx i).ne')]
      rw [show Real.log (torusWeightScale L D p) + (∑ i, Real.log (torusLocalRatio (A z) i r)) -
          (Real.log (torusWeightScale L D p) + ∑ i, Real.log (torusPrefixRatio (A z) i)) =
          (∑ i, Real.log (torusLocalRatio (A z) i r)) - ∑ i, Real.log (torusPrefixRatio (A z) i) by ring,
        ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    · simp only [E, torusPrefixEstimate, ite_eq_right hcut, sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hTrue : Measurable (fun z ↦ torusFullWeight (A z)) := (hM _).const_mul _
  have hE : Measurable E := continuous_abs.measurable.comp
    ((measurable_torusPrefixEstimate_of A hM r).log.sub hTrue.log)
  have hInt := hSum.mono_nonneg hE.aestronglyMeasurable (ae_of_all _ fun _ ↦ abs_nonneg _) hDom
  refine ⟨hInt, (integral_mono_ae hInt hSum hDom).trans ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hLocal i).1]
  calc
    _ ≤ ∑ _i : Fin (L * L), ((L * L : ℕ) : ℝ) * B := Finset.sum_le_sum fun i _ ↦ (hLocal i).2
    _ = _ := by simp [pow_two, mul_assoc]

/-- The previous true-history mass times the log error of the unnormalized
candidate. The full-graph scale is the same in the approximate and true norms. -/
def denseBathOrderedWeightHistoryError {k n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hn : n < k) (h : Fin n → Fin p) (a : Fin p) (r : ℕ) : ℝ :=
  let prev := sharpOrderedPrefix e hn.le
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let rows := bornDefectRows A (reportedSites next) (sharpOrderedLabels next (Fin.snoc h a))
  sharpOrderedHistoryMass A prev h *
    |Real.log (torusPrefixEstimate rows r) -
      Real.log (torusWeightScale L D p * sharpOrderedWeight A e n h a)|

/-- The fixed-prefix candidate error bound under the original Gaussian
law, obtained by integrating first under the normalized true-history tilt. -/
theorem denseBath_sharpOrderedWeight_log_integral_le {k n : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hn : n < k) (h : Fin n → Fin p) (a : Fin p) (r : ℕ) (hD : D ≠ 0) (hp : p ≠ 0)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let prev := sharpOrderedPrefix e hn.le
    let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
    let ν := gaussianGraphBornTilt (G := G) (D := D) (reportedSites prev) (sharpOrderedLabels prev h)
    let Q (U : Finset (TorusVertex L L)) (v w : TorusVertex L L) :=
      bornDefectCrossRatio (G := G) (D := D) (reportedSites next) (sharpOrderedLabels next (Fin.snoc h a)) U v w
    (∀ U v w, v ≠ w → v ∉ U → w ∉ U →
      Integrable (fun z ↦ |Real.log (Q U v w z)|) ν ∧
        (∫ z, |Real.log (Q U v w z)| ∂ν) ≤ C * Real.exp (-β * G.dist v w)) →
    let E (z : gaussianGraphSamples G D p) := denseBathOrderedWeightHistoryError (gaussianGraphRows z) e hn h a r
    Integrable E μ ∧ (∫ z, E z ∂μ) ≤
      (((L * L : ℕ) : ℝ) ^ 2 * (C * Real.exp (-β * ((r + 1 : ℕ) : ℝ)))) / (p : ℝ) ^ n := by
  intro G μ prev next ν Q hDecay E
  let K := reportedSites next
  let labels := sharpOrderedLabels next (Fin.snoc h a)
  let A (z : gaussianGraphSamples G D p) := bornDefectRows (gaussianGraphRows z) K labels
  let F (z : gaussianGraphSamples G D p) :=
    |Real.log (torusPrefixEstimate (A z) r) - Real.log (torusFullWeight (A z))|
  let B := C * Real.exp (-β * ((r + 1 : ℕ) : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hν : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hA := hν.ae_le (gaussianGraph_bornDefect_ae_pos (G := G) hD hp K labels)
  have hM (U : Finset (TorusVertex L L)) : Measurable fun z ↦ partialContraction (A z) U :=
    measurable_gaussianGraph_bornDefectContraction K U labels
  have hLocal (i : Fin (L * L)) :=
    denseBath_prefixError_integral_le_of_decay ν A hA hM i r hB (by
      intro U v w hvw hv hw hdist
      obtain ⟨hInt, hQ⟩ := hDecay U v w hvw hv hw
      have hd : ((r + 1 : ℕ) : ℝ) ≤ G.dist v w := by exact_mod_cast hdist
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hβ))
      exact ⟨hInt, hQ.trans (mul_le_mul_of_nonneg_left hExp hC)⟩)
  obtain ⟨hInt, hF⟩ := denseBath_prefixEstimate_log_integral_le ν A hD hp hA hM r hLocal
  have hE : E = fun z ↦ sharpOrderedHistoryMass (gaussianGraphRows z) prev h * F z := by
    funext z
    simp only [E, F, A, K, labels, denseBathOrderedWeightHistoryError, torusFullWeight,
      sharpOrderedWeight, dite_eq_left hn, prev, next]
  rw [hE]
  obtain ⟨hIntegrable, hMean⟩ := sharpOrderedHistoryMass_integral_mul prev h F hInt
  refine ⟨hIntegrable, ?_⟩
  rw [hMean]
  exact div_le_div_of_nonneg_right hF (by positivity)

omit [NeZero L] [Fact (1 < L)] in
/-- The uniform candidate-prefix log error at the dense-bath bond threshold.
The Gaussian expectation is weighted by the actual preceding record mass. -/
theorem denseBath_orderedWeight_true_history_log_error {kBox : ℕ} (hp : 1 < p)
    (hkBox : 0 < kBox) (hD : max 64 (11 * kBox) ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] {k : ℕ}
          (e : Fin k ↪ TorusVertex L L),
        (∀ origin : TorusVertex L L, ∃ i j : Fin kBox,
          (origin.1 + (i.val : ZMod L), origin.2 + (j.val : ZMod L)) ∉ reportedSites e) →
        ∀ {n : ℕ} (hn : n < k) (h : Fin n → Fin p) (a : Fin p) (r : ℕ),
          let G := torusGraph L L
          let μ := gaussianGraphLaw G D p
          let E (z : gaussianGraphSamples G D p) :=
            denseBathOrderedWeightHistoryError (gaussianGraphRows z) e hn h a r
          Integrable E μ ∧ (∫ z, E z ∂μ) ≤
            (((L * L : ℕ) : ℝ) ^ 2 * (C * Real.exp (-β * ((r + 1 : ℕ) : ℝ)))) / (p : ℝ) ^ n := by
  obtain ⟨C, β, hC, hβ, hDecay⟩ := denseBath_bornDefectCrossRatio_log_decay hp hkBox hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ k e hBath n hn h a r
  have hD₀ : D ≠ 0 := by have := (le_max_left 64 (11 * kBox)).trans hD; omega
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let prev := sharpOrderedPrefix e hn.le
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  have hNext : reportedSites next ⊆ reportedSites e := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨Fin.castLE (Nat.succ_le_of_lt hn) i, Finset.mem_univ _, rfl⟩
  have hBathNext (origin : TorusVertex L L) : ∃ i j : Fin kBox,
      (origin.1 + (i.val : ZMod L), origin.2 + (j.val : ZMod L)) ∉ reportedSites next := by
    obtain ⟨i, j, h⟩ := hBath origin
    exact ⟨i, j, fun hmem ↦ h (hNext hmem)⟩
  exact denseBath_sharpOrderedWeight_log_integral_le e hn h a r hD₀ hp₀ hC.le hβ.le
    (hDecay L (reportedSites prev) (reportedSites next) (sharpOrderedLabels prev h)
      (sharpOrderedLabels next (Fin.snoc h a)) hBathNext)

end PEPSProofs.ReadoutBorn
