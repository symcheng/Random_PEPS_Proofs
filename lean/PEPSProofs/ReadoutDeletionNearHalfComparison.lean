import PEPSProofs.ReadoutPositive

/-! Pointwise comparison of noisy and traced readout contractions. -/

open scoped BigOperators Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem weightedOperators_update (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (U : Finset V) (v : V) (c : Fin 2 → ℝ) :
    weightedOperators A (Function.update w v c) U =
      Function.update (weightedOperators A w U) v
        (if v ∈ U then weightedGram A (fun _ ↦ c) v else 1) := by
  funext u
  by_cases h : u = v
  · subst u
    simp [weightedOperators, weightedGram]
  · simp [weightedOperators, weightedGram, Function.update_of_ne h]

set_option maxHeartbeats 1000000 in
private theorem contractWeights_update_le (A : SiteRows G D 2) (w : V → Fin 2 → ℝ)
    (U : Finset V) (v : V) (c : Fin 2 → ℝ) (hw : ∀ u s, 0 ≤ w u s) (hc : ∀ s, w v s ≤ c s) :
    contractWeights A w U ≤ contractWeights A (Function.update w v c) U := by
  by_cases hv : v ∈ U
  · let r (s : Fin 2) := c s - w v s
    let M := weightedOperators A w U
    have hr (u : V) (s : Fin 2) : 0 ≤ (Function.update w v r) u s := by
      by_cases hu : u = v
      · subst u
        simpa [r] using sub_nonneg.mpr (hc s)
      · simpa [Function.update_of_ne hu] using hw u s
    have hR : 0 ≤ contractWeights A (Function.update w v r) U := by
      rw [contractWeights_eq_partialContraction A _ hr]
      exact partialContraction_nonneg _ _
    have hGram : weightedGram A (fun _ ↦ c) v =
        weightedGram A (fun _ ↦ r) v + weightedGram A w v := by
      ext i j
      simp only [weightedGram, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      exact (sub_add_cancel _ _).symm
    have hEq : contractWeights A (Function.update w v c) U =
        contractWeights A (Function.update w v r) U + contractWeights A w U := by
      unfold contractWeights
      rw [weightedOperators_update, weightedOperators_update]
      simp only [hv, ite_true, hGram, normalizedContraction, doubleContraction_update_eq_trace,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re, add_div]
      change _ = _ + (doubleContraction M).re / _
      have hSelf := doubleContraction_update_eq_trace M v (M v)
      rw [Function.update_eq_self] at hSelf
      rw [hSelf]
      simp [M, weightedOperators, hv]
    linarith
  · unfold contractWeights
    rw [weightedOperators_update, ite_eq_right hv]
    have hg : weightedOperators A w U v = 1 := by simp [weightedOperators, hv]
    rw [← hg, Function.update_eq_self]

/-- Partial contractions increase under pointwise increases of
nonnegative diagonal physical effect weights. -/
theorem contractWeights_mono (A : SiteRows G D 2) (U : Finset V) {w w' : V → Fin 2 → ℝ}
    (hw : ∀ v s, 0 ≤ w v s) (hle : ∀ v s, w v s ≤ w' v s) :
    contractWeights A w U ≤ contractWeights A w' U := by
  let mix (S : Finset V) (v : V) (s : Fin 2) := if v ∈ S then w' v s else w v s
  have hMix (S : Finset V) : contractWeights A w U ≤ contractWeights A (mix S) U := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert v S hv ih =>
      have hOld (u : V) (s : Fin 2) : 0 ≤ mix S u s := by
        by_cases hu : u ∈ S
        · simpa [mix, hu] using (hw u s).trans (hle u s)
        · simpa [mix, hu] using hw u s
      have hvOld (s : Fin 2) : mix S v s ≤ w' v s := by simpa [mix, hv] using hle v s
      have hStep := contractWeights_update_le A (mix S) U v (w' v) hOld hvOld
      have hEq : Function.update (mix S) v (w' v) = mix (insert v S) := by
        funext u s
        by_cases hu : u = v
        · subst u
          simp [mix]
        · simp [mix, hu]
      exact ih.trans (hEq ▸ hStep)
  simpa only [mix, Finset.mem_univ, ite_true] using hMix Finset.univ

/-- A scalar at each active site multiplies the contraction by their
product. Scalars at inactive sites do not enter the product. -/
theorem contractWeights_site_scale (A : SiteRows G D 2) (U : Finset V)
    (w : V → Fin 2 → ℝ) (c : V → ℝ) :
    contractWeights A (fun v s ↦ c v * w v s) U =
      (∏ v ∈ U, c v) * contractWeights A w U := by
  let W := weightedOperators A w U
  let k (v : V) := if v ∈ U then c v else 1
  have hw : weightedOperators A (fun v s ↦ c v * w v s) U = fun v ↦ (k v : ℂ) • W v := by
    funext v
    by_cases hv : v ∈ U
    · ext i j
      simp only [weightedOperators, W, k, hv, ite_true, Matrix.smul_apply, smul_eq_mul,
        weightedGram, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul, mul_assoc]
    · simp [weightedOperators, W, k, hv]
  unfold contractWeights normalizedContraction
  rw [hw]
  change (doubleContraction (fun v ↦ (k v : ℂ) • W v)).re / _ = _
  simp only [doubleContraction, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    ← Finset.mul_sum, ← Complex.ofReal_prod, Complex.re_ofReal_mul, mul_div_assoc]
  have hk : (∏ v, k v) = ∏ v ∈ U, c v := by
    have hFilter : (Finset.univ.filter fun v ↦ v ∈ U) = U := by ext v; simp
    rw [← hFilter, Finset.prod_filter]
  rw [hk]

/-- Tracing the readout effects in `T` changes the positive weighted
contraction by at most a factor `(2*q)^{|T ∩ U|}` in the lower direction.
This holds for each fixed tensor realization and record. -/
theorem contraction_forget_readouts_lower (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (h : V → Option (Fin 2)) (T U : Finset V) :
    (2 * q) ^ (T ∩ U).card * contraction A q (fun v ↦ if v ∈ T then none else h v) U ≤
      contraction A q h U := by
  let g (v : V) := if v ∈ T then none else h v
  let c (v : V) := if v ∈ T then 2 * q else 1
  have hc (v : V) : 0 ≤ c v := by dsimp only [c]; split <;> positivity
  have hBound : ∀ v s, c v * effectWeight q g v s ≤ effectWeight q h v s := by
    intro v s
    by_cases hv : v ∈ T
    · cases hh : h v with
      | none => simp [c, g, hv, effectWeight, hh]; linarith
      | some a =>
        by_cases has : a = s <;> simp [c, g, hv, hh, effectWeight, flipWeight, has] <;> linarith
    · simp [c, g, hv, effectWeight]
  have hPos (v : V) (s : Fin 2) : 0 ≤ c v * effectWeight q g v s :=
    mul_nonneg (hc v) (effectWeight_nonneg hq (by linarith) g v s)
  have hMono := contractWeights_mono A U hPos hBound
  rw [contractWeights_site_scale] at hMono
  have hProd : (∏ v ∈ U, c v) = (2 * q) ^ (T ∩ U).card := by
    have ht : (U.filter fun v ↦ v ∈ T) = T ∩ U := by ext v; simp [and_comm]
    rw [← ht, ← Finset.prod_const, Finset.prod_filter]
  rw [hProd] at hMono
  exact hMono

end PEPSProofs.ReadoutBorn
