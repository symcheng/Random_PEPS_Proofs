import PEPSProofs.ReadoutDeletionStepAverage
import PEPSProofs.ReadoutRoot

/-! Uniform binary-channel bound for the bounded-size torus regime. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem sum_extended_contraction (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : h v = none) :
    contraction A q (extendReport h v 0) U + contraction A q (extendReport h v 1) U =
      2 * contraction A q h U := by
  let M := weightedOperators A (effectWeight q h) U
  let O (a : Fin 2) := if v ∈ U then weightedGram A (fun _ ↦ flipWeight q a) v else 1
  have hSet (a : Fin 2) : contraction A q (extendReport h v a) U =
      normalizedContraction (Function.update M v (O a)) := by
    unfold contraction contractWeights
    congr 1
    funext w
    by_cases hw : w = v
    · subst w
      simp [M, O, weightedOperators, weightedGram, effectWeight, extendReport]
    · simp [M, weightedOperators, weightedGram, effectWeight, extendReport, Function.update_of_ne hw]
  have hSum : O 0 + O 1 = (2 : ℂ) • M v := by
    by_cases hU : v ∈ U
    · ext i j
      simp only [O, M, hU, ite_true, weightedOperators, weightedGram, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, effectWeight, hv, Option.elim_none,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := sum_flipWeight q s
      rw [Fin.sum_univ_two] at hs
      rw [← add_mul, ← Complex.ofReal_add, hs]
      norm_num
      ring
    · simp [O, M, weightedOperators, hU, two_smul]
  rw [hSet, hSet]
  calc
    _ = normalizedContraction (Function.update M v (O 0 + O 1)) := by
      simp only [normalizedContraction, doubleContraction_update_eq_trace, Matrix.mul_add,
        Matrix.trace_add, Complex.add_re, add_div]
    _ = 2 * normalizedContraction M := by
      rw [hSum]
      simp only [normalizedContraction, doubleContraction_update_eq_trace, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      rw [← doubleContraction_update_eq_trace, Function.update_eq_self]
      rw [two_mul, Complex.add_re, add_div, ← two_mul]
    _ = _ := rfl

/-- A fresh noisy report has unit total mass, including the default law
when the denominator is zero. -/
theorem sum_conditionalReport (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : h v = none) :
    ∑ a : Fin 2, conditionalReport A q h U v a = 1 := by
  rw [Fin.sum_univ_two, conditionalReport, conditionalReport]
  by_cases hU : contraction A q h U = 0
  · norm_num [hU]
  · rw [ite_eq_right hU, ite_eq_right hU, ← add_div, sum_extended_contraction A q h U v hv]
    exact div_self (mul_ne_zero (by norm_num) hU)

private theorem conditionalReport_readout_interval (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : V → Option (Fin 2)) (U : Finset V)
    (v : V) (a : Fin 2) (hv : h v = none) (hU : 0 < contraction A q h U) :
    q ≤ conditionalReport A q h U v a ∧ conditionalReport A q h U v a ≤ 1 - q := by
  have hLow (a : Fin 2) : q ≤ conditionalReport A q h U v a := by
    have hWeight (w : V) (s : Fin 2) :
        0 ≤ Function.update (effectWeight q h) v (flipWeight 0 a) w s := by
      by_cases hEq : w = v
      · subst w
        by_cases hEq' : a = s <;> simp [flipWeight, hEq']
      · rw [Function.update_of_ne hEq]
        exact effectWeight_nonneg hq (by linarith) h _ _
    have hSharp : 0 ≤ rootContraction A q 0 h U v a := by
      rw [rootContraction, contractWeights_eq_partialContraction _ _ hWeight]
      exact partialContraction_nonneg _ _
    have hIdentity := rootContraction_sub_contraction A q h U v a hv
    rw [rootContraction_eq_contraction_extend] at hIdentity
    rw [conditionalReport, ite_eq_right hU.ne', le_div_iff₀ (mul_pos (by norm_num) hU)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * q by linarith) hSharp]
  have hPair : conditionalReport A q h U v 0 + conditionalReport A q h U v 1 = 1 := by
    simpa only [Fin.sum_univ_two] using sum_conditionalReport A q h U v hv
  refine ⟨hLow a, ?_⟩
  fin_cases a
  · change conditionalReport A q h U v 0 ≤ _
    linarith [hLow 1]
  · change conditionalReport A q h U v 1 ≤ _
    linarith [hLow 0]

theorem stepError_le_flip_pointwise (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (hD : D ≠ 0)
    (H B : Finset V) (v : V) (hv : v ∉ H)
    (hp : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A q h U) :
    stepError A q H B v ≤ 1 - 2 * q := by
  have hq₂ : q ≤ 1 := by linarith
  have hProb (h : H → Fin 2) : 0 ≤ historyProbability A q H h := by
    rw [historyProbability_eq_contraction A hq hq₂ hD]
    exact div_nonneg (hp _ _).le (mul_nonneg (by positivity) (hp _ _).le)
  have hSum : (∑ h : H → Fin 2, historyProbability A q H h) = 1 := by
    simp_rw [historyProbability_eq_contraction A hq hq₂ hD]
    rw [← Finset.sum_div, sum_contraction_history A q H Finset.univ,
      div_self (mul_pos (by positivity) (hp _ _)).ne']
  unfold stepError
  calc
    _ ≤ ∑ h : H → Fin 2, historyProbability A q H h * (1 - 2 * q) := by
      refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_ (hProb h)
      have hFresh : history H h v = none := by simp [history, hv]
      have hAbs (a : Fin 2) :
          |conditionalReport A q (history H h) Finset.univ v a -
            conditionalReport A q (history H h) B v a| ≤ 1 - 2 * q := by
        obtain ⟨h₁, h₂⟩ := conditionalReport_readout_interval A hq hq₁ (history H h) Finset.univ v a hFresh (hp _ _)
        obtain ⟨h₃, h₄⟩ := conditionalReport_readout_interval A hq hq₁ (history H h) B v a hFresh (hp _ _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [totalVariation, Fin.sum_univ_two]
      linarith [hAbs 0, hAbs 1]
    _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]

/-- The error of two conditionals passed through the same binary flip
channel is at most its contrast for every torus size. -/
theorem torusStepError_le_flip {L : ℕ} [NeZero L] [Fact (1 < L)] (D : ℕ)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ) (hv : v ∉ H) :
    torusStepError D q H v R ≤ 1 - 2 * q := by
  unfold torusStepError
  let μ := gaussianGraphLaw (torusGraph L L) D 2
  let f (x : gaussianGraphSamples (torusGraph L L) D 2) := stepError (gaussianGraphRows x) q H (torusPrefixBall v R) v
  have hNN : 0 ≤ᵐ[μ] f := by
    filter_upwards [gaussianGraph_contraction_ae_pos (G := torusGraph L L) hq (by linarith : q < 1) hD] with x hp
    change 0 ≤ stepError (gaussianGraphRows x) q H (torusPrefixBall v R) v
    unfold stepError totalVariation
    refine Finset.sum_nonneg fun h _ ↦ mul_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
    rw [historyProbability_eq_contraction _ hq.le (by linarith) hD]
    exact div_nonneg (hp _ _).le (mul_nonneg (by positivity) (hp _ _).le)
  have hLe : f ≤ᵐ[μ] fun _ ↦ 1 - 2 * q := by
    filter_upwards [gaussianGraph_contraction_ae_pos (G := torusGraph L L) hq (by linarith : q < 1) hD] with x hp
    exact stepError_le_flip_pointwise (gaussianGraphRows x) hq.le hq₁ hD H _ v hv hp
  have hi : Integrable (fun _ ↦ 1 - 2 * q) μ := integrable_const _
  have := integral_mono_of_nonneg hNN hi hLe
  simpa [μ] using this

/-- Past the vertex-count cutoff, no connected support can leave the ball. -/
theorem torusStepError_eq_zero_of_card_le_radius {L : ℕ} [NeZero L] [Fact (1 < L)] (D : ℕ)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ)
    (hR : Fintype.card (TorusVertex L L) ≤ R) : torusStepError D q H v R = 0 := by
  let Q := torusGraph L L
  let B := torusPrefixBall v R
  have hU : exteriorRootComponents Q B v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨_, hEq, hOut⟩ := (mem_exteriorRootComponents Q B v S).mp hS
    have hOutside : ¬ replicaRootComponent Q (S.erase v) v ⊆ B := by rw [hEq]; exact hOut
    have hSize := torus_rootComponent_card_ge (S.erase v) v R hOutside
    rw [hEq] at hSize
    have hCard := Finset.card_le_univ S
    omega
  rw [torusStepError_eq_integral_stepErrorFromResummation D hq hq₁ hD]
  change (∫ x, stepErrorFromResummation (gaussianGraphRows x) q H B v ∂gaussianGraphLaw Q D 2) = 0
  simp only [stepErrorFromResummation, resummedActivity, hU, Finset.sum_empty, abs_zero,
    zero_div, Finset.sum_const_zero, integral_zero]

end PEPSProofs.ReadoutBorn
