import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Lower-tail estimate for the number of independent good rectangles. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}

/-- Each good rectangle contributes one to the count. -/
noncomputable def goodIndicator (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ ↦ 1)

omit [MeasurableSpace Ω] in
private theorem exp_goodIndicator (A : Set Ω) (x : Ω) :
    Real.exp (-Real.log 2 * goodIndicator A x) =
      1 - A.indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
  classical
  by_cases hx : x ∈ A
  · simp [goodIndicator, hx, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · simp [goodIndicator, hx]

private theorem mgf_goodIndicator [IsProbabilityMeasure μ] {A : Set Ω} (hm : MeasurableSet A) :
    mgf (goodIndicator A) μ (-Real.log 2) = 1 - μ.real A / 2 := by
  simp_rw [mgf, exp_goodIndicator]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hm),
    integral_const, integral_indicator_const _ hm]
  simp [div_eq_mul_inv]

/-- If every independent event has probability at least `π₀`, the chance of
observing fewer than half that many successes is bounded by the manuscript exponent. -/
theorem measure_goodCount_le_exp [IsProbabilityMeasure μ] (A : I → Set Ω)
    (hm : ∀ i, MeasurableSet (A i)) (hIndep : iIndepFun (fun i ↦ goodIndicator (A i)) μ)
    {π₀ : ℝ} (hπ : 0 ≤ π₀) (hprob : ∀ i, π₀ ≤ μ.real (A i)) :
    μ.real {x | (∑ i, goodIndicator (A i) x) ≤ π₀ * Fintype.card I / 2} ≤
      Real.exp (-(π₀ * Fintype.card I) / 8) := by
  let X := fun i ↦ goodIndicator (A i)
  have hXm (i : I) : Measurable (X i) := measurable_const.indicator (hm i)
  have hInt (i : I) : Integrable (fun x ↦ Real.exp (-Real.log 2 * X i x)) μ := by
    simp_rw [X, exp_goodIndicator]
    exact (integrable_const _).sub ((integrable_const _).indicator (hm i))
  have ht : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have hsInt := hIndep.integrable_exp_mul_sum hXm (s := Finset.univ) (fun i _ ↦ hInt i)
  have htail := measure_le_le_exp_mul_mgf (X := ∑ i, X i)
    (π₀ * Fintype.card I / 2) ht hsInt
  have hmgf : mgf (∑ i, X i) μ (-Real.log 2) ≤ Real.exp (-(π₀ * Fintype.card I) / 2) := by
    rw [hIndep.mgf_sum hXm Finset.univ]
    calc
      _ ≤ ∏ _ : I, Real.exp (-π₀ / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i _ ↦ ?_
        rw [mgf_goodIndicator (hm i)]
        exact (by linarith [hprob i] : 1 - μ.real (A i) / 2 ≤ -π₀ / 2 + 1).trans
          (Real.add_one_le_exp _)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring
  change μ.real {x | (∑ i, X i x) ≤ _} ≤ _
  simp only [Finset.sum_apply] at htail
  refine htail.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hcount : 0 ≤ π₀ * (Fintype.card I : ℝ) / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hlog hcount]

end PEPSProofs.GaugeGrouping
