import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Transfer from conditional sign tables to the input law in
`thm:signedlocalproducts`. The sign choices can act by symmetries of
the original sample, so no regular conditional probability is needed. -/

namespace PEPSProofs.SignedLocalProduct

open Finset MeasureTheory Filter
open scoped BigOperators Topology

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I]

/-- Averaging over a finite family of symmetries preserves the mass
of the success event. Each choice must preserve the whole input law. -/
theorem integral_average_indicator (F : I → Ω → Ω) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    {S : Set Ω} (hS : MeasurableSet S) :
    Integrable (fun ω ↦ 𝔼 i, S.indicator (1 : Ω → ℝ) (F i ω)) μ ∧
      (∫ ω, 𝔼 i, S.indicator (1 : Ω → ℝ) (F i ω) ∂μ) = μ.real S := by
  have hi (i : I) : Integrable (fun ω ↦ S.indicator (1 : Ω → ℝ) (F i ω)) μ :=
    (hF i).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hS)
  have he (i : I) : (∫ ω, S.indicator (1 : Ω → ℝ) (F i ω) ∂μ) = μ.real S := by
    have h := integral_map (μ := μ) (hF i).measurable.aemeasurable
      ((measurable_const.indicator hS : Measurable (S.indicator (1 : Ω → ℝ))).aestronglyMeasurable)
    rw [(hF i).map_eq] at h
    exact h.symm.trans (integral_indicator_one hS)
  simp only [Fintype.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum univ fun i _ ↦ hi i).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ hi i)]
  simp only [he, ← Fintype.expect_eq_sum_div_card, Fintype.expect_const]

/-- Data with too few good tubes may always succeed. Their contribution
is at most their probability, with no independence assumption on S and B. -/
theorem success_le_of_symmetries (F : I → Ω → Ω) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    {S B : Set Ω} (hS : MeasurableSet S) (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood : ∀ᵐ ω ∂μ, ω ∉ B → (𝔼 i, S.indicator (1 : Ω → ℝ) (F i ω)) ≤ δ) :
    μ.real S ≤ δ + μ.real B := by
  obtain ⟨hi, he⟩ := integral_average_indicator F hF hS
  have hb : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [← he]
  refine (integral_mono_ae hi ((integrable_const δ).add hb) ?_).trans_eq ?_
  · filter_upwards [hgood] with ω hω
    by_cases hw : ω ∈ B
    · simp only [Pi.add_apply, Set.indicator_of_mem hw, Pi.one_apply]
      refine expect_le univ_nonempty fun i _ ↦ ?_
      by_cases hs : F i ω ∈ S
      · simpa [hs] using hδ
      · simp [hs, add_nonneg hδ zero_le_one]
    · simpa [hw] using hω hw
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const δ) hb, integral_indicator_one hB]
    simp

end PEPSProofs.SignedLocalProduct
