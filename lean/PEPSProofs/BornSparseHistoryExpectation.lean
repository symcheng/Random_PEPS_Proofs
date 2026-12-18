import PEPSProofs.BornSparseHistoryEstimate

/-! Sum the cross-ratio decay bound over the actual ordinary truncation
error terms of one fixed sharp-history normalizer. -/

open MeasureTheory
open TNLean.PEPS (torusGraph TorusVertex)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

/-- Measurability of the log error in the normalizer of a fixed sharp history. -/
theorem measurable_bornSharpSparseOrderedLogError (H : Finset (TorusVertex L L))
    (y : H → Fin p) (r : ℕ) :
    Measurable (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
      |Real.log (bornSharpSparseOrderedEstimate (gaussianGraphRows z) H y r) -
        Real.log (partialContraction (bornDefectRows (gaussianGraphRows z) H y) Finset.univ)|) := by
  exact continuous_abs.measurable.comp
    ((Real.measurable_log.comp (measurable_gaussianGraph_bornSharpSparseOrderedEstimate H y r)).sub
      (Real.measurable_log.comp (measurable_gaussianGraph_bornDefectContraction H Finset.univ y)))

/-- A bound for every actual omitted-site cross-ratio gives the mean log
error of the normalizer, without any extra moment assumption on the ratio
product. The estimate uses the number of ordered pairs of torus sites. -/
theorem bornSharpSparseOrderedEstimate_log_integral_le (hD : D ≠ 0)
    (μ : Measure (gaussianGraphSamples (torusGraph L L) D p))
    (H : Finset (TorusVertex L L)) (y : H → Fin p) (r : ℕ)
    (hF : ∀ᵐ z ∂μ, ∀ U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U)
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let v (i : Fin (L * L)) := (rowMajorIndex L).symm i
    let M (i j : Fin (L * L)) (z : gaussianGraphSamples (torusGraph L L) D p) :=
      |Real.log (bornSharpOrderedTailCrossRatio (gaussianGraphRows z) H y i j r)|
    let E (z : gaussianGraphSamples (torusGraph L L) D p) :=
      |Real.log (bornSharpSparseOrderedEstimate (gaussianGraphRows z) H y r) -
        Real.log (partialContraction (bornDefectRows (gaussianGraphRows z) H y) Finset.univ)|
    (∀ i, v i ∉ H → ∀ j, v j ∈ bornSparseOmittedSites H i r → Integrable (M i j) μ ∧
      (∫ z, M i j z ∂μ) ≤ C * θ ^ (torusGraph L L).dist (v i) (v j)) →
    Integrable E μ ∧ (∫ z, E z ∂μ) ≤ ((L * L : ℕ) : ℝ) ^ 2 * (C * θ ^ (r + 1)) := by
  intro v M E hCross
  let B := C * θ ^ (r + 1)
  let T (i j : Fin (L * L)) (z : gaussianGraphSamples (torusGraph L L) D p) :=
    if v i ∈ H then 0 else if v j ∈ bornSparseOmittedSites H i r then M i j z else 0
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg hθ _)
  have hTerm (i j : Fin (L * L)) : Integrable (T i j) μ ∧ (∫ z, T i j z ∂μ) ≤ B := by
    by_cases hi : v i ∈ H
    · simp only [T, hi, ite_true, integral_zero]
      exact ⟨integrable_zero _ _ μ, hB⟩
    · by_cases hj : v j ∈ bornSparseOmittedSites H i r
      · obtain ⟨hInt, h⟩ := hCross i hi j hj
        have hdist : r + 1 ≤ (torusGraph L L).dist (v i) (v j) := bornSparseOmitted_dist_lt H i j r hj
        have hp : θ ^ (torusGraph L L).dist (v i) (v j) ≤ θ ^ (r + 1) :=
          pow_le_pow_of_le_one hθ hθ₁ hdist
        simpa only [T, hi, hj, ite_false, ite_true] using
          And.intro hInt (h.trans (mul_le_mul_of_nonneg_left hp hC))
      · simp only [T, hi, hj, ite_false, integral_zero]
        exact ⟨integrable_zero _ _ μ, hB⟩
  have hInner (i : Fin (L * L)) : Integrable (fun z ↦ ∑ j, T i j z) μ :=
    integrable_finsetSum _ (fun j _ ↦ (hTerm i j).1)
  have hSum : Integrable (fun z ↦ ∑ i, ∑ j, T i j z) μ :=
    integrable_finsetSum _ (fun i _ ↦ hInner i)
  have hLe : ∀ᵐ z ∂μ, E z ≤ ∑ i, ∑ j, T i j z := by
    filter_upwards [hF] with z hz
    refine (bornSharpSparseOrderedEstimate_log_abs_le (gaussianGraphRows z) hD H y r hz).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hi : v i ∈ H
    · simp [T, hi, v]
    · have h := bornSharpOrderedLocalRatio_log_abs_le_crossRatios (gaussianGraphRows z) H y i r hi
        (fun U ↦ (hz U).ne')
      simpa only [T, hi, ite_false, M, v] using h
  have hE : Integrable E μ := hSum.mono_nonneg
    (measurable_bornSharpSparseOrderedLogError H y r).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ abs_nonneg _) hLe
  refine ⟨hE, (integral_mono_ae hE hSum hLe).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hInner i)]
  calc
    _ ≤ ∑ _i : Fin (L * L), ∑ _j : Fin (L * L), B := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum _ (fun j _ ↦ (hTerm i j).1)]
      exact Finset.sum_le_sum fun j _ ↦ (hTerm i j).2
    _ = _ := by simp [B, pow_two, mul_assoc]

end PEPSProofs.ReadoutBorn
