import PEPSProofs.ReadoutHistory

/-! Pointwise completeness of the exterior factor. -/

open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private def reportOperator (A : SiteRows G D 2) (q : ℝ) (U : Finset V) (v : V)
    (a : Fin 2) : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  weightedOperators A (effectWeight q (fun _ ↦ some a)) U v

private def traceOperator (A : SiteRows G D 2) (U : Finset V) (v : V) :
    Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  weightedOperators A (effectWeight 0 (fun _ ↦ none)) U v

private theorem sum_reportOperator (A : SiteRows G D 2) (q : ℝ) (U : Finset V)
    (v : V) (i j : SiteIndex G D v) :
    (∑ a : Fin 2, reportOperator A q U v a i j) = 2 * traceOperator A U v i j := by
  by_cases hv : v ∈ U
  · simp only [reportOperator, traceOperator, weightedOperators, hv, ite_true, weightedGram, Matrix.of_apply,
      effectWeight, Option.elim_some, Option.elim_none]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_flipWeight]
    push_cast
    ring
  · simp [reportOperator, traceOperator, weightedOperators, hv, two_mul]

private theorem product_sum_history (A : SiteRows G D 2) (q : ℝ) (H U : Finset V)
    (i j : ∀ v, SiteIndex G D v) :
    (∑ h : H → Fin 2, ∏ v, weightedOperators A (effectWeight q (history H h)) U v (i v) (j v)) =
      (2 : ℂ) ^ H.card * ∏ v, traceOperator A U v (i v) (j v) := by
  have h_prod (h : H → Fin 2) :
      (∏ v, weightedOperators A (effectWeight q (history H h)) U v (i v) (j v)) =
        (∏ v : H, reportOperator A q U v.val (h v) (i v) (j v)) *
          ∏ v : ↑(Hᶜ), traceOperator A U v.val (i v) (j v) := by
    rw [← Finset.prod_mul_prod_compl H, ← Finset.prod_coe_sort H, ← Finset.prod_coe_sort Hᶜ]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [weightedOperators, effectWeight, history, v.property, reportOperator, weightedGram]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [weightedOperators, effectWeight, history, Finset.mem_compl.mp v.property, traceOperator, weightedGram]
  simp_rw [h_prod, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v : H ↦ fun a : Fin 2 ↦ reportOperator A q U v.val a (i v) (j v))]
  simp_rw [sum_reportOperator, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, mul_assoc]
  let f (v : V) := traceOperator A U v (i v) (j v)
  change (2 : ℂ) ^ H.card * ((∏ v : H, f v) * ∏ v : ↑(Hᶜ), f v) = _
  rw [Finset.prod_coe_sort H f, Finset.prod_coe_sort Hᶜ f, Finset.prod_mul_prod_compl H]

/-- Summing the history likelihood insertion over binary reports cancels the
uniform history factor for every partial contraction, including an exterior. -/
theorem sum_contraction_history (A : SiteRows G D 2) (q : ℝ) (H U : Finset V) :
    (∑ h : H → Fin 2, contraction A q (history H h) U) =
      (2 : ℝ) ^ H.card * contraction A q (fun _ ↦ none) U := by
  unfold contraction contractWeights normalizedContraction
  rw [← Finset.sum_div, ← mul_div_assoc]
  simp only [doubleContraction]
  rw [← Complex.re_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (H → Fin 2))), product_sum_history,
    ← Finset.mul_sum]
  simp only [traceOperator, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem exterior_history_average (A : SiteRows G D 2) (q : ℝ) (H U : Finset V)
    (hU : contraction A q (fun _ ↦ none) U ≠ 0) :
    (∑ h : H → Fin 2, contraction A q (history H h) U / contraction A q (fun _ ↦ none) U) /
        (2 : ℝ) ^ H.card = 1 := by
  rw [← Finset.sum_div, sum_contraction_history A q H U, mul_div_cancel_right₀ _ hU, div_self]
  positivity

end PEPSProofs.ReadoutBorn
