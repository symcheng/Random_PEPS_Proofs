import PEPSProofs.ReadoutWickRoot

/-! Exact eight-copy moments and the sharp activity's fourth moment. -/

open ManyBody (Edge)
open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem wickNativeProducts_join {p t : ℕ} (w : V → Fin p → Fin 2 → ℝ) (w' : V → Fin t → Fin 2 → ℝ)
    (m : V → Finset (Fin p)) (m' : V → Finset (Fin t)) (x : gaussianGraphSamples G D 2) :
    ((∏ j, doubleContraction (wickReplicaOperators w m x j)) / ((D : ℂ) ^ p) ^ Fintype.card (Edge G)) *
      ((∏ j, doubleContraction (wickReplicaOperators w' m' x j)) / ((D : ℂ) ^ t) ^ Fintype.card (Edge G)) =
      (∏ j, doubleContraction (wickReplicaOperators (wickJoinWeights w w') (wickJoinMasks m m') x j)) /
        ((D : ℂ) ^ (p + t)) ^ Fintype.card (Edge G) := by
  rw [div_mul_div_comm, Fin.prod_univ_add, pow_add (D : ℂ) p t, mul_pow]
  simp only [wickReplicaOperators_join_first, wickReplicaOperators_join_second]

/-- Four readout pairs use the same physical effects on every pair. -/
def wickEightWeights (w : V → Fin 2 → Fin 2 → ℝ) : V → Fin 8 → Fin 2 → ℝ :=
  wickJoinWeights (wickJoinWeights w w) (wickJoinWeights w w)

/-- Keep the four replica masks independent when forming the fourth moment. -/
def wickEightMasks (m₀ m₁ m₂ m₃ : V → Finset (Fin 2)) : V → Finset (Fin 8) :=
  wickJoinMasks (wickJoinMasks m₀ m₁) (wickJoinMasks m₂ m₃)

omit [Fintype V] [LinearOrder V] in
theorem sum_wickEightWeights (w : V → Fin 2 → Fin 2 → ℝ) (hw : ∀ v j, ∑ s, w v j s = 1) :
    ∀ v j, ∑ s, wickEightWeights w v j s = 1 :=
  sum_wickJoinWeights (sum_wickJoinWeights hw hw) (sum_wickJoinWeights hw hw)

theorem wickPairSector_mul_four_eq_eight (w : V → Fin 2 → Fin 2 → ℝ)
    (m₀ m₁ m₂ m₃ : V → Finset (Fin 2)) (x : gaussianGraphSamples G D 2) :
    (wickPairSector w m₀ x * wickPairSector w m₁ x) * (wickPairSector w m₂ x * wickPairSector w m₃ x) =
      (∏ j, doubleContraction (wickReplicaOperators (wickEightWeights w) (wickEightMasks m₀ m₁ m₂ m₃) x j)) /
        ((D : ℂ) ^ 8) ^ Fintype.card (Edge G) := by
  rw [wickPairSector_mul_eq_four, wickPairSector_mul_eq_four]
  exact wickNativeProducts_join (wickJoinWeights w w) (wickJoinWeights w w)
    (wickJoinMasks m₀ m₁) (wickJoinMasks m₂ m₃) x

theorem wickPairSector_mul_four_integrable (w : V → Fin 2 → Fin 2 → ℝ) (hw : ∀ v j, ∑ s, w v j s = 1)
    (m₀ m₁ m₂ m₃ : V → Finset (Fin 2)) :
    Integrable (fun x ↦ (wickPairSector w m₀ x * wickPairSector w m₁ x) *
      (wickPairSector w m₂ x * wickPairSector w m₃ x)) (gaussianGraphLaw G D 2) := by
  simp_rw [wickPairSector_mul_four_eq_eight]
  simpa only [Fintype.card_fin] using wickMixedNative_integrable (G := G) (D := D) _
    (sum_wickEightWeights w hw) (wickEightMasks m₀ m₁ m₂ m₃)

/-- The native eight-copy moment of four sectors, including their exact physical
weights and one relative-permutation edge factor per actual bond. -/
theorem wickPairSector_mul_four_integral (hD : 0 < D) (w : V → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ v j, ∑ s, w v j s = 1) (m₀ m₁ m₂ m₃ : V → Finset (Fin 2)) :
    let M := wickEightMasks m₀ m₁ m₂ m₃
    (∫ x, (wickPairSector w m₀ x * wickPairSector w m₁ x) *
      (wickPairSector w m₂ x * wickPairSector w m₃ x) ∂gaussianGraphLaw G D 2) =
      ∑ π : (v : V) → Equiv.Perm (M v),
        (∏ v, wickReplicaCoefficient (wickEightWeights w v) (M v) (π v)) *
          ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
            (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) := by
  dsimp only
  simp_rw [wickPairSector_mul_four_eq_eight]
  simpa only [Fintype.card_fin] using wickMixedNative_integral (G := G) hD _
    (sum_wickEightWeights w hw) (wickEightMasks m₀ m₁ m₂ m₃)

private abbrev RootMasks (B S : Finset V) (r : V) := (v : V) → ↥(wickPairMasks B S r v)

/-- The fourth moment of one orientation, before subtracting the other. -/
def wickRootOrientationFourthMoment (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (q : ℝ) (h : V → Option (Fin 2)) (B S : Finset V) (r : V) (a k : Fin 2) : ℂ :=
  let f (m : RootMasks B S r) (x : gaussianGraphSamples G D 2) :=
    wickPairSector (wickRootWeights q h r a k) (fun v ↦ (m v).val) x
  ∑ m : Fin 4 → RootMasks B S r,
    ∫ x, (f (m 0) x * f (m 1) x) * (f (m 2) x * f (m 3) x) ∂gaussianGraphLaw G D 2

/-- The orientation sum contains exactly the native eight-copy Wick terms on
the allowed site masks. -/
theorem wickRootOrientationFourthMoment_eq_spinSum (hD : 0 < D) (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a k : Fin 2) :
    wickRootOrientationFourthMoment G D q h B S r a k =
      ∑ m : Fin 4 → ((v : V) → ↥(wickPairMasks B S r v)),
        let M := wickEightMasks (fun v ↦ (m 0 v).val) (fun v ↦ (m 1 v).val)
          (fun v ↦ (m 2 v).val) (fun v ↦ (m 3 v).val)
        ∑ π : (v : V) → Equiv.Perm (M v),
          (∏ v, wickReplicaCoefficient (wickEightWeights (wickRootWeights q h r a k) v) (M v) (π v)) *
            ∏ e : Edge G, (wickSpinEdgeWeight D (Equiv.Perm.ofSubtype (π e.val.1))
              (Equiv.Perm.ofSubtype (π e.val.2)) : ℂ) := by
  unfold wickRootOrientationFourthMoment
  exact Finset.sum_congr rfl fun m _ ↦ wickPairSector_mul_four_integral hD _
    (fun v j ↦ sum_wickRootWeights q h r v a k j) (fun v ↦ (m 0 v).val) (fun v ↦ (m 1 v).val)
    (fun v ↦ (m 2 v).val) (fun v ↦ (m 3 v).val)

set_option maxHeartbeats 1000000 in
private theorem wickRootOrientationFourth_integrable_and_integral (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a k : Fin 2) :
    let A (x : gaussianGraphSamples G D 2) := ∑ m : RootMasks B S r,
      wickPairSector (wickRootWeights q h r a k) (fun v ↦ (m v).val) x
    Integrable (fun x ↦ (A x).re ^ 4) (gaussianGraphLaw G D 2) ∧
      (∫ x, (A x).re ^ 4 ∂gaussianGraphLaw G D 2) = (wickRootOrientationFourthMoment G D q h B S r a k).re := by
  classical
  let f (m : RootMasks B S r) (x : gaussianGraphSamples G D 2) :=
    wickPairSector (wickRootWeights q h r a k) (fun v ↦ (m v).val) x
  let A (x : gaussianGraphSamples G D 2) := ∑ m, f m x
  let P (m : Fin 4 → RootMasks B S r) (x : gaussianGraphSamples G D 2) :=
    (f (m 0) x * f (m 1) x) * (f (m 2) x * f (m 3) x)
  change Integrable (fun x ↦ (A x).re ^ 4) _ ∧ (∫ x, (A x).re ^ 4 ∂_) = _
  have hf (m : Fin 4 → RootMasks B S r) : Integrable (P m) (gaussianGraphLaw G D 2) :=
    wickPairSector_mul_four_integrable _ (fun v j ↦ sum_wickRootWeights q h r v a k j) _ _ _ _
  have hpow (x : gaussianGraphSamples G D 2) : A x ^ 4 = ∑ m, P m x := by
    unfold A
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_four]
    unfold P
    ac_rfl
  have hcast (x : gaussianGraphSamples G D 2) : (↑((A x).re ^ 4) : ℂ) = A x ^ 4 := by
    rw [Complex.ofReal_pow]
    congr 1
    simp only [A, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ wickPairSector_ofReal_re _ _ _
  constructor
  · have hsum : Integrable (fun x ↦ ∑ m : Fin 4 → RootMasks B S r, P m x) (gaussianGraphLaw G D 2) :=
      integrable_finsetSum Finset.univ (fun m _ ↦ hf m)
    refine hsum.re.congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      change (∑ m, P m x).re = (A x).re ^ 4
      rw [← hpow x, ← hcast x, Complex.ofReal_re]
  · rw [← Complex.ofReal_re (∫ x, (A x).re ^ 4 ∂gaussianGraphLaw G D 2)]
    simp_rw [← integral_complex_ofReal, hcast, hpow]
    rw [integral_finsetSum _ (fun m _ ↦ hf m)]
    rfl

private theorem fourth_sub_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  have h' := pow_le_pow_left₀ (sq_nonneg (x - y)) h 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), h']

/-- The fourth moment in the near-half readout estimate follows from two
eight-copy orientation sums. -/
theorem lintegral_deletionSharpActivity_fourth_le_wick (q : ℝ) (h : V → Option (Fin 2))
    (B S : Finset V) (r : V) (a : Fin 2) :
    (∫⁻ x, deletionSharpActivity q h B S r a x ^ (4 : ℕ) ∂gaussianGraphLaw G D 2) ≤
    ENNReal.ofReal (8 * ((wickRootOrientationFourthMoment G D q h B S r a 0).re +
      (wickRootOrientationFourthMoment G D q h B S r a 1).re)) := by
  classical
  let A (k : Fin 2) (x : gaussianGraphSamples G D 2) := (∑ m : RootMasks B S r,
    wickPairSector (wickRootWeights q h r a k) (fun v ↦ (m v).val) x).re
  have hfour (k : Fin 2) := wickRootOrientationFourth_integrable_and_integral (G := G) (D := D) q h B S r a k
  have hA (k : Fin 2) : Integrable (fun x ↦ A k x ^ 4) (gaussianGraphLaw G D 2) := (hfour k).1
  have hM (k : Fin 2) : (∫ x, A k x ^ 4 ∂gaussianGraphLaw G D 2) =
      (wickRootOrientationFourthMoment G D q h B S r a k).re := (hfour k).2
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (8 * (A 0 x ^ 4 + A 1 x ^ 4)) ∂gaussianGraphLaw G D 2 := by
      refine lintegral_mono fun x ↦ ?_
      unfold deletionSharpActivity
      rw [← ENNReal.ofReal_pow (abs_nonneg _) 4, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul,
        sharpRootActivity_eq_sum_wickPairSectors, Complex.sub_re]
      exact ENNReal.ofReal_le_ofReal (fourth_sub_le (A 0 x) (A 1 x))
    _ = _ := by
      have hIntegrable : Integrable (fun x ↦ 8 * (A 0 x ^ 4 + A 1 x ^ 4)) (gaussianGraphLaw G D 2) :=
        ((hA 0).add (hA 1)).const_mul (8 : ℝ)
      rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable (Filter.Eventually.of_forall fun x ↦ by
        change 0 ≤ 8 * (A 0 x ^ 4 + A 1 x ^ 4)
        positivity), integral_const_mul, integral_add (hA 0) (hA 1), hM, hM]

end PEPSProofs.ReadoutBorn
