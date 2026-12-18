import PEPSProofs.ReadoutLocal

/-! The exact noise factor at the antisymmetric root insertion. -/

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [Fintype V] in
theorem weightedGram_report_sub_trace (A : SiteRows G D 2) (q : ℝ) (v : V) (a : Fin 2) :
    weightedGram A (fun _ ↦ flipWeight q a) v - weightedGram A (fun _ _ ↦ 1 / 2) v =
      ((1 - 2 * q : ℝ) : ℂ) •
        (weightedGram A (fun _ ↦ flipWeight 0 a) v - weightedGram A (fun _ _ ↦ 1 / 2) v) := by
  ext i j
  simp only [weightedGram, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : a = s <;> simp only [flipWeight, h, ite_true, ite_false] <;> push_cast <;> ring

/-- Only the root report uses the alternate crossover probability `r`. -/
def rootContraction (A : SiteRows G D 2) (q r : ℝ) (h : V → Option (Fin 2))
    (U : Finset V) (v : V) (a : Fin 2) : ℝ :=
  contractWeights A (Function.update (effectWeight q h) v (flipWeight r a)) U

theorem rootContraction_eq_contraction_extend (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (a : Fin 2) :
    rootContraction A q q h U v a = contraction A q (extendReport h v a) U := by
  unfold rootContraction contraction
  congr 1
  funext w s
  by_cases h : w = v
  · subst w
    simp [extendReport, effectWeight]
  · simp [extendReport, effectWeight, Function.update_of_ne h]

private theorem normalizedContraction_update_sub (M : SiteOperators G D) (v : V)
    (O P : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    normalizedContraction (Function.update M v (O - P)) =
      normalizedContraction (Function.update M v O) - normalizedContraction (Function.update M v P) := by
  simp only [normalizedContraction, doubleContraction_update_eq_trace, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, sub_div]

private theorem normalizedContraction_update_smul (M : SiteOperators G D) (v : V) (c : ℝ)
    (O : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) :
    normalizedContraction (Function.update M v ((c : ℂ) • O)) =
      c * normalizedContraction (Function.update M v O) := by
  simp only [normalizedContraction, doubleContraction_update_eq_trace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

private theorem rootContraction_eq_update (A : SiteRows G D 2) (q r : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (a : Fin 2) :
    rootContraction A q r h U v a = normalizedContraction
      (Function.update (weightedOperators A (effectWeight q h) U) v
        (if v ∈ U then weightedGram A (fun _ ↦ flipWeight r a) v else 1)) := by
  unfold rootContraction contractWeights
  congr 1
  funext w
  by_cases hw : w = v
  · subst w
    simp [weightedOperators, weightedGram]
  · simp [weightedOperators, weightedGram, Function.update_of_ne hw]

theorem rootContraction_sub_contraction (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (a : Fin 2) (hv : h v = none) :
    rootContraction A q q h U v a - contraction A q h U =
      (1 - 2 * q) * (rootContraction A q 0 h U v a - contraction A q h U) := by
  let M := weightedOperators A (effectWeight q h) U
  have hM : M v = if v ∈ U then weightedGram A (fun _ _ ↦ 1 / 2) v else 1 := by
    simp [M, weightedOperators, weightedGram, effectWeight, hv]
  have hF : contraction A q h U = normalizedContraction (Function.update M v
      (if v ∈ U then weightedGram A (fun _ _ ↦ 1 / 2) v else 1)) := by
    rw [← hM, Function.update_eq_self]
    rfl
  rw [rootContraction_eq_update, rootContraction_eq_update, hF]
  by_cases hvU : v ∈ U
  · simp only [hvU, ite_true]
    rw [← normalizedContraction_update_sub, ← normalizedContraction_update_sub,
      weightedGram_report_sub_trace, normalizedContraction_update_smul]
  · simp [M, hvU]

/-- The weighted determinant has an exact factor `1 - 2*q`, with every
nonroot report held fixed. -/
theorem determinant_extendReport_factor (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U B : Finset V) (v : V) (a : Fin 2) (hv : h v = none) :
    contraction A q (extendReport h v a) U * contraction A q h B -
        contraction A q h U * contraction A q (extendReport h v a) B =
      (1 - 2 * q) * (rootContraction A q 0 h U v a * contraction A q h B -
        contraction A q h U * rootContraction A q 0 h B v a) := by
  rw [← rootContraction_eq_contraction_extend, ← rootContraction_eq_contraction_extend]
  linear_combination contraction A q h B * rootContraction_sub_contraction A q h U v a hv -
    contraction A q h U * rootContraction_sub_contraction A q h B v a hv

end PEPSProofs.ReadoutBorn
