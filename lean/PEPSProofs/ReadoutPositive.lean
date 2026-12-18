import PEPSProofs.ReadoutLocal

/-! Positivity of every noisy partial contraction on the original Gaussian
law, using the squared-amplitude representation of the finite tensor. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev PartialOutcome (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :=
  (v : V) → Fin 2 ⊕ SiteIndex G D v

private def partialCoeff (A : SiteRows G D 2) (U : Finset V) (σ : PartialOutcome G D) : ℂ :=
  ∑ η : Edge G → Fin D, ∏ v, partialAmplitude A U v (σ v) (atSite v η)

private theorem doubleContraction_activity_eq_sum_sq (A : SiteRows G D 2) (U : Finset V) :
    doubleContraction (activityOperators A U) = ((∑ σ : PartialOutcome G D,
      Complex.normSq (partialCoeff A U σ) : ℝ) : ℂ) := by
  classical
  symm
  have h := finite_double_layer_summation (K := Edge G → Fin D)
    (fun v ↦ (Finset.univ : Finset (Fin 2 ⊕ SiteIndex G D v)))
    (fun v s η ↦ partialAmplitude A U v s (atSite v η))
  simpa only [Fintype.piFinset_univ, partialCoeff, Complex.star_def, partialAmplitude_gram,
    doubleContraction] using h

private def partialScale (w : V → Fin 2 → ℝ) (v : V) : Fin 2 ⊕ SiteIndex G D v → ℝ
  | .inl s => Real.sqrt (2 * w v s)
  | .inr _ => 1

private theorem partialAmplitude_weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (U : Finset V) (v : V) (s : Fin 2 ⊕ SiteIndex G D v) (i : SiteIndex G D v) :
    partialAmplitude (weightedRows A w) U v s i = (partialScale w v s : ℂ) * partialAmplitude A U v s i := by
  cases s <;> by_cases hv : v ∈ U <;> simp [partialAmplitude, hv, weightedRows, partialScale, mul_left_comm]

private theorem partialCoeff_weightedRows (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (U : Finset V) (σ : PartialOutcome G D) :
    partialCoeff (weightedRows A w) U σ = (∏ v, (partialScale w v (σ v) : ℂ)) * partialCoeff A U σ := by
  simp only [partialCoeff, partialAmplitude_weightedRows, Finset.prod_mul_distrib, Finset.mul_sum]

private theorem weightedOperators_eq_activityOperators (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (hw : ∀ v s, 0 ≤ w v s) (U : Finset V) :
    weightedOperators A w U = activityOperators (weightedRows A w) U := by
  funext v
  simp only [weightedOperators, activityOperators, activeGram_weightedRows A w hw]

theorem doubleContraction_weightedOperators_im (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (hw : ∀ v s, 0 ≤ w v s) (U : Finset V) : (doubleContraction (weightedOperators A w U)).im = 0 := by
  rw [weightedOperators_eq_activityOperators A w hw, doubleContraction_activity_eq_sum_sq, Complex.ofReal_im]

theorem contraction_pos_of_partialContraction_pos (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0) (h : V → Option (Fin 2))
    (U : Finset V) (hU : 0 < partialContraction A U) : 0 < contraction A q h U := by
  let w := effectWeight q h
  have hw (v : V) (s : Fin 2) : 0 < w v s := by
    cases hv : h v with
    | none => norm_num [w, effectWeight, hv]
    | some a =>
      simp only [w, effectWeight, hv, Option.elim_some, flipWeight]
      split
      · exact sub_pos.mpr hq₁
      · exact hq
  have h_w (v : V) (s : Fin 2 ⊕ SiteIndex G D v) : 0 < partialScale w v s := by
    cases s with
    | inl s => exact Real.sqrt_pos.2 (mul_pos (by norm_num) (hw v s))
    | inr i => exact zero_lt_one
  have h_scale (σ : PartialOutcome G D) : (∏ v, (partialScale w v (σ v) : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ Complex.ofReal_ne_zero.mpr (h_w v (σ v)).ne'
  classical
  have h_coeff (σ : PartialOutcome G D) :
      partialCoeff (weightedRows A w) U σ = 0 ↔ partialCoeff A U σ = 0 := by
    rw [partialCoeff_weightedRows, mul_eq_zero, or_iff_right (h_scale σ)]
  have h_den : 0 < (D : ℝ) ^ Fintype.card (Edge G) := by exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hD) _
  rw [partialContraction, doubleContraction_activity_eq_sum_sq, Complex.ofReal_re] at hU
  obtain ⟨σ, _, hσ⟩ := (Finset.sum_pos_iff_of_nonneg (fun σ _ ↦ Complex.normSq_nonneg _)).mp
    ((div_pos_iff_of_pos_right h_den).mp hU)
  rw [contraction_eq_partialContraction A hq.le hq₁.le, partialContraction,
    doubleContraction_activity_eq_sum_sq, Complex.ofReal_re]
  refine div_pos (Finset.sum_pos' (fun σ _ ↦ Complex.normSq_nonneg _) ⟨σ, Finset.mem_univ _, ?_⟩) h_den
  exact Complex.normSq_pos.mpr ((h_coeff σ).not.mpr (Complex.normSq_pos.mp hσ))

/-- All histories and all local regions are positive almost surely, on one
joint draw of the actual PEPS tensors. -/
theorem gaussianGraph_contraction_ae_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0) :
    ∀ᵐ z ∂gaussianGraphLaw G D 2, ∀ (h : V → Option (Fin 2)) (U : Finset V),
      0 < contraction (gaussianGraphRows z) q h U :=
  (gaussianGraph_partialContraction_ae_pos hD (by decide : 1 < 2)).mono fun z hz h U ↦
    contraction_pos_of_partialContraction_pos (gaussianGraphRows z) hq hq₁ hD h U (hz U)

end PEPSProofs.ReadoutBorn
