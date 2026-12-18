import Measurement

/-! A version of the sparse sampling result for real separation parameters and
arbitrary admissible comparison points. The executed sampler still uses the
midpoint for the rounded graph distance. We compare the radius and every
realized execution budget with the requested rate. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV)
open Circuit (SamplingEval rows)

namespace SparseRates

/-- The percolation condition is exactly nonemptiness of the comparison interval. -/
theorem interval {γ x y : ℝ} :
    γ * (x + y) < 1 ↔ ∃ z : ℝ, γ * x < z ∧ z ≤ 1 - γ * y := by
  rw [mul_add, ← lt_sub_iff_add_lt]
  exact ⟨fun h ↦ ⟨_, h, le_rfl⟩, fun ⟨_, h, h'⟩ ↦ h.trans_le h'⟩

/-- Rounding separation up leaves integral distances unchanged. The
measured-site multiplier is at least one, so the comparison interval
can only get larger. -/
theorem round_up {γ x y r z : ℝ} (hγ : 1 ≤ γ) (hx : 0 < x) (hy : 0 < y)
    (hr : 2 ≤ r) (hl : γ ^ (2 / r) * x < z) (hu : z ≤ 1 - γ ^ (2 / r) * y) :
    let R := ⌈r⌉₊
    let a := γ ^ (2 / (R : ℝ))
    2 ≤ R ∧ (∀ d : ℕ, R ≤ d ↔ r ≤ (d : ℝ)) ∧ a * (x + y) < 1 ∧
      a * x ≤ γ ^ (2 / r) * x ∧ z ≤ 1 - a * y := by
  intro R a
  have hR : r ≤ (R : ℝ) := Nat.le_ceil r
  have hR₂ : (2 : ℝ) ≤ R := hr.trans hR
  have hpos : 0 < r := by linarith
  have ha : a ≤ γ ^ (2 / r) :=
    Real.rpow_le_rpow_of_exponent_le hγ (div_le_div_of_nonneg_left (by norm_num) hpos hR)
  have hax := mul_le_mul_of_nonneg_right ha hx.le
  have hay : z ≤ 1 - a * y :=
    hu.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ha hy.le) _)
  exact ⟨by exact_mod_cast hR₂, fun _ ↦ Nat.ceil_le,
    interval.mpr ⟨z, hax.trans_lt hl, hay⟩, hax, hay⟩

/-- The midpoint rate at the rounded separation loses at most a factor
of two on the logarithmic scale, even at the upper endpoint. -/
theorem compare_rate {u U v z a : ℝ} (hu : 0 < u) (huU : u ≤ U)
    (hUz : U < z) (hzv : z ≤ v) (ha : 0 < a) :
    let θ₀ := (u / ((u + v) / 2)) ^ a
    let θ := (U / z) ^ a
    0 < θ ∧ θ < 1 ∧ θ₀ ^ 2 ≤ θ := by
  intro θ₀ θ
  have hU := hu.trans_le huU
  have hz := hU.trans hUz
  have hv := hz.trans_le hzv
  have hm : 0 < (u + v) / 2 := by positivity
  have hs : u * z ≤ ((u + v) / 2) ^ 2 := by
    nlinarith only [sq_nonneg (u - v), mul_le_mul_of_nonneg_left hzv hu.le]
  refine ⟨Real.rpow_pos_of_pos (div_pos hU hz) _,
    Real.rpow_lt_one (div_nonneg hU.le hz.le) ((div_lt_one hz).mpr hUz) ha, ?_⟩
  dsimp only [θ₀, θ]
  rw [Real.rpow_pow_comm (div_pos hu hm).le a 2]
  apply Real.rpow_le_rpow (sq_nonneg _) _ ha.le
  refine le_trans ?_ (div_le_div_of_nonneg_right huU hz.le)
  rw [div_pow, div_le_div_iff₀ (pow_pos hm 2) hz]
  nlinarith only [mul_le_mul_of_nonneg_left hs hu.le]

/-- Transfer both the radius and the two polynomial factors. The
multiplicative constants do not depend on separation or system size. -/
theorem compare_budgets {D : ℕ} {C θ₀ θ X : ℝ} (hD : 0 < D) (hC : 1 ≤ C) (hX : 1 ≤ X)
    (h₀ : 0 < θ₀) (h₀' : θ₀ < 1) (ht : 0 < θ) (ht' : θ < 1) (hcmp : θ₀ ^ 2 ≤ θ) :
    let b₀ := -Real.log θ₀
    let b := -Real.log θ
    let c₀ := 24 * C / (1 - θ₀) ^ 2
    let c := 96 * C / (1 - θ) ^ 2
    let a₀ := 64 * Real.log D / b₀
    let a := 128 * Real.log D / b
    1 + 4 / b₀ * Real.log (c₀ * X) ≤ 1 + 8 / b * Real.log (c * X) ∧
      c₀ ^ a₀ ≤ c ^ a ∧ X ^ (2 * a₀) ≤ X ^ (2 * a) := by
  intro b₀ b c₀ c a₀ a
  have hb₀ : 0 < b₀ := neg_pos.mpr (Real.log_neg h₀ h₀')
  have hb : 0 < b := neg_pos.mpr (Real.log_neg ht ht')
  have hb' : b ≤ 2 * b₀ := by
    have hlog := Real.log_le_log (pow_pos h₀ 2) hcmp
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    dsimp only [b, b₀]
    linarith only [hlog]
  have hd₀ := sub_pos.mpr h₀'
  have hd := sub_pos.mpr ht'
  have hs : (1 - θ) ^ 2 ≤ 4 * (1 - θ₀) ^ 2 := by
    have h : 1 - θ ≤ 2 * (1 - θ₀) := by nlinarith only [hcmp, sq_nonneg (1 - θ₀)]
    exact (pow_le_pow_left₀ hd.le h 2).trans (by rw [mul_pow]; norm_num)
  have hc₀ : 1 ≤ c₀ := by
    refine (le_div_iff₀ (pow_pos hd₀ 2)).mpr ?_
    nlinarith only [hC, mul_pos h₀ hd₀, h₀]
  have hcc : c₀ ≤ c := by
    refine (div_le_div_iff₀ (pow_pos hd₀ 2) (pow_pos hd 2)).mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hC)]
  have hD' := Real.log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
  have ha₀ : 0 ≤ a₀ := div_nonneg (mul_nonneg (by norm_num) hD') hb₀.le
  have ha : a₀ ≤ a := by
    refine (div_le_div_iff₀ hb₀ hb).mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_left hb' hD']
  have hrc : 4 / b₀ ≤ 8 / b := (div_le_div_iff₀ hb₀ hb).mpr (by linarith only [hb'])
  have hcX := one_le_mul_of_one_le_of_one_le hc₀ hX
  refine ⟨add_le_add le_rfl (mul_le_mul hrc ?_ (Real.log_nonneg hcX) (by positivity)), ?_, ?_⟩
  · exact Real.log_le_log (zero_lt_one.trans_le hcX)
      (mul_le_mul_of_nonneg_right hcc (zero_le_one.trans hX))
  · exact (Real.rpow_le_rpow (zero_le_one.trans hc₀) hcc ha₀).trans
      (Real.rpow_le_rpow_of_exponent_le (hc₀.trans hcc) ha)
  · exact Real.rpow_le_rpow_of_exponent_le hX (mul_le_mul_of_nonneg_left ha (by norm_num))

variable {L D p k : ℕ}

/-- The explicit prefactor and rate for any comparison point control
both bounds of the existing integer-separation sampler. -/
theorem parameters (hk : 0 < k) (hL : 0 < L) (hD : 0 < D) (hp : 1 < p) {r s t z : ℝ} (hr : 2 ≤ r)
    (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hl : bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s < z)
    (hu : z ≤ 1 - bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltRingWeight D p s)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1) :
    let R := ⌈r⌉₊
    let C := bornTiltCrossRatioLogConstant D p R s t
    let θ₀ := bornTiltCrossRatioRate D p R s t (bornTiltReferenceWeight D p R s)
    let θ := ((bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s) /
      z) ^ (1 - 1 / t)
    let b₀ := -Real.log θ₀
    let b := -Real.log θ
    let c₀ := 24 * C / (1 - θ₀) ^ 2
    let c := 96 * C / (1 - θ) ^ 2
    let a₀ := 64 * Real.log D / b₀
    let a := 128 * Real.log D / b
    let Y := ((k * p * (L * L) : ℕ) : ℝ)
    let X := Y / (ε * η)
    2 ≤ R ∧
      bornTiltMeasuredMultiplier D p s ^ (2 / (R : ℝ)) *
        (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1 ∧
      1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      1 + 4 / b₀ * Real.log (c₀ * X) ≤ 1 + 8 / b * Real.log (c * X) ∧
      (6 * (p : ℝ) + 26) * c₀ ^ a₀ * Y * X ^ (2 * a₀) ≤
        (6 * (p : ℝ) + 26) * c ^ a * Y * X ^ (2 * a) := by
  intro R C θ₀ θ b₀ b c₀ c a₀ a Y X
  have hγ := bornTiltMeasuredMultiplier_ge_one D p s
  have hx := bornTiltInteriorWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc
  have hy := bornTiltRingWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc
  obtain ⟨hR, _, hPerc, hcmp, hz⟩ := round_up hγ hx hy hr hl hu
  have hi : 0 < bornTiltInflatedInteriorWeight D p R s :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hγ) _) hx
  have hExp := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  obtain ⟨hθ, hθ', hpow⟩ := compare_rate hi hcmp hl hz hExp
  have hC : 1 ≤ C := bornTiltCrossRatioLogConstant_ge_one hD hp hs hs₁ hc
  obtain ⟨h₀, h₀', hb₀p⟩ := bornSparseSampling_rate_bounds hD hp hs hs₁ ht hc hPerc
  have hb₀ : 0 < b₀ := neg_pos.mpr (Real.log_neg h₀ h₀')
  obtain ⟨hX, _, _⟩ := bornSparseSampling_complexity_bounds hk hL hD (zero_lt_one.trans hp)
    hb₀ hb₀p hε hε₁.le hη hη₁.le
  obtain ⟨hradius, hconst, hpoly⟩ := compare_budgets hD hC hX h₀ h₀' hθ hθ' hpow
  refine ⟨hR, hPerc, hC, hθ, hθ', hradius, ?_⟩
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have hc' : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC)) (sq_nonneg _)
  have hscale : 0 ≤ 6 * (p : ℝ) + 26 := by positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst hscale) hY)
    hpoly (Real.rpow_nonneg (zero_le_one.trans hX) _) ?_
  exact mul_nonneg (mul_nonneg hscale (Real.rpow_nonneg hc' _)) hY

variable [NeZero L]

/-- The tilted log estimate uses the same C and θ that appear in
the draw bound, for each history and each candidate label. -/
theorem decay [Fact (1 < L)] (e : Fin k ↪ TorusVertex L L)
    (hD : 0 < D) (hp : 1 < p) {r s t z : ℝ} (hr : 2 ≤ r)
    (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hl : bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s < z)
    (hu : z ≤ 1 - bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltRingWeight D p s)
    (hSep : ∀ i j : Fin k, i ≠ j → r ≤ ((torusGraph L L).dist (e i) (e j) : ℝ))
    (hc' : bornTiltSkippedCost D p s < ⊤) (hc₁ : bornTiltSharpCost D p s < ⊤) :
    let R := ⌈r⌉₊
    let C := bornTiltCrossRatioLogConstant D p R s t
    let θ := ((bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s) /
      z) ^ (1 - 1 / t)
    sharpSparseCrossRatioDecay e D p C θ := by
  classical
  intro R C θ
  have hγ := bornTiltMeasuredMultiplier_ge_one D p s
  have hx := bornTiltInteriorWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc
  have hy := bornTiltRingWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc
  obtain ⟨hR, hdist, _, hcmp, hz⟩ := round_up hγ hx hy hr hl hu
  have hi : 0 < bornTiltInflatedInteriorWeight D p R s :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hγ) _) hx
  have hl' : bornTiltInflatedInteriorWeight D p R s < z := hcmp.trans_lt hl
  have hzp := hi.trans hl'
  have he := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  have hθ : bornTiltCrossRatioRate D p R s t z ≤ θ :=
    Real.rpow_le_rpow (div_pos hi hzp).le (div_le_div_of_nonneg_right hcmp hzp.le) he.le
  have hC : 1 ≤ C := bornTiltCrossRatioLogConstant_ge_one hD hp hs hs₁ hc
  intro n hn h a
  dsimp only
  let prev := sharpOrderedPrefix e hn.le
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let H := reportedSites prev
  let K := reportedSites next
  intro U hKU v w hvw hv hw
  have hHK : H ⊆ K := sharpOrderedPrefix_sites_succ e (Nat.succ_le_of_lt hn)
  have hSepK : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → R ≤ (torusGraph L L).dist i j := by
    intro i hi' j hj hne
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
    exact (hdist _).mpr (hSep _ _ (fun hEq ↦ hne (congrArg e hEq)))
  obtain ⟨hInt, hlog⟩ := bornDefectCrossRatio_log_le_geometric_rate hD hp H K
    (sharpOrderedLabels prev h) (sharpOrderedLabels next (Fin.snoc h a))
    U v w hvw hv hw hHK hKU hs hs₁ ht hc hc' hc₁ (lt_of_lt_of_le (by decide) hR)
    hSepK hl' hz
  have hpos : 0 < bornTiltCrossRatioRate D p R s t z :=
    Real.rpow_pos_of_pos (div_pos hi hzp) _
  exact ⟨hInt, hlog.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hθ _)
    (zero_le_one.trans hC))⟩

/-- An outer failure bound supplies a measurable success event on which
the asserted accuracy holds pointwise, including for an actual return law. -/
theorem success_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {err : Ω → ℝ} {ε η : ℝ} (hf : μ.real {x | ε < err x} ≤ η) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - η ≤ μ.real G ∧ ∀ x ∈ G, err x ≤ ε := by
  let bad := {x | ε < err x}
  have hm := measurableSet_toMeasurable μ bad
  refine ⟨(toMeasurable μ bad)ᶜ, hm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm, Measure.real, measure_toMeasurable]
    exact sub_le_sub_left hf _
  · intro x hx
    exact le_of_not_gt fun h ↦ hx (subset_toMeasurable μ bad h)

variable [NeZero p]

/-- The sparse sampler on the simple torus. The radius is computed
without using the tensors, the comparison point, or the uniform draws.
The TV bound concerns the probabilities of the actual outputs. -/
theorem sparse_real [Fact (1 < L)] [Fact (2 < L)]
    (hk : 0 < k) (e : Fin k ↪ TorusVertex L L)
    (hD : 0 < D) (hp : 1 < p) {r s t z : ℝ} (hr : 2 ≤ r)
    (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hl : bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s < z)
    (hu : z ≤ 1 - bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltRingWeight D p s)
    (hSep : ∀ i j : Fin k, i ≠ j → r ≤ ((torusGraph L L).dist (e i) (e j) : ℝ))
    (hc' : bornTiltSkippedCost D p s < ⊤) (hc₁ : bornTiltSharpCost D p s < ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1) :
    let R := ⌈r⌉₊
    let C := bornTiltCrossRatioLogConstant D p R s t
    let θ₀ := bornTiltCrossRatioRate D p R s t (bornTiltReferenceWeight D p R s)
    let θ := ((bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s) /
      z) ^ (1 - 1 / t)
    let b := -Real.log θ
    let c := 96 * C / (1 - θ) ^ 2
    let a := 128 * Real.log D / b
    let Y := ((k * p * (L * L) : ℕ) : ℝ)
    let X := Y / (ε * η)
    let ℓ := sharpSparseSamplingRadius L p k C θ₀ ε η
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let ν := Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval)
    let E (A : SquareTorusRows L D p) := countedSharpSparseTranscript A e ℓ
    let err (x : gaussianGraphSamples (torusGraph L L) D p) :=
      finiteTV (sharpOrderedHistoryMass (gaussianGraphRows x) e)
        (fun h ↦ ν.real {u | (E (gaussianGraphRows x) u).run.1 = h})
    1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ sharpSparseCrossRatioDecay e D p C θ ∧
      SamplingEval (m := k) (p := p) rows id E ∧
      (∃ G, MeasurableSet G ∧ 1 - η ≤ μ.real G ∧ ∀ x ∈ G, err x ≤ ε) ∧
      (ℓ : ℝ) ≤ 1 + 8 / b * Real.log (c * X) ∧
      ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤
        (6 * (p : ℝ) + 26) * c ^ a * Y * X ^ (2 * a) := by
  intro R C θ₀ θ b c a Y X ℓ μ ν E err
  obtain ⟨hR, hPerc, hC, hθ, hθ', hradius, hbudget⟩ :=
    parameters hk (NeZero.pos L) hD hp hr hs hs₁ ht hc hl hu hε hε₁ hη hη₁
  have hSep' : ∀ i j : Fin k, i ≠ j → R ≤ (torusGraph L L).dist (e i) (e j) :=
    fun i j hij ↦ Nat.ceil_le.mpr (hSep i j hij)
  obtain ⟨hEval, hFail, hRadius, hCost⟩ := sparse_with_circuit hk e hD hp hR hSep'
    hs hs₁ ht hε hε₁ hη hη₁ hc hc' hc₁ hPerc
  exact ⟨hC, hθ, hθ', decay e hD hp hr hs hs₁ ht hc hl hu hSep hc' hc₁, hEval,
    success_event (μ := μ) (err := err) hFail, hRadius.trans hradius,
    fun A u ↦ (hCost A u).trans hbudget⟩

/-- For periods one and two, exact contraction keeps the native labelled
edges. Radius zero and the same uniform upper bound work for every seed. -/
theorem small_real (hk : 0 < k) (e : Fin k ↪ TorusVertex L L) (hL : L ≤ 2)
    (hD : 0 < D) (hp : 1 < p) {r s t z : ℝ} (hr : 2 ≤ r)
    (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hl : bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s < z)
    (hu : z ≤ 1 - bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltRingWeight D p s)
    {ε η : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hη₁ : η < 1) :
    let R := ⌈r⌉₊
    let C := bornTiltCrossRatioLogConstant D p R s t
    let θ := ((bornTiltMeasuredMultiplier D p s ^ (2 / r) * bornTiltInteriorWeight D p s) /
      z) ^ (1 - 1 / t)
    let b := -Real.log θ
    let c := 96 * C / (1 - θ) ^ 2
    let a := 128 * Real.log D / b
    let Y := ((k * p * (L * L) : ℕ) : ℝ)
    let X := Y / (ε * η)
    let ℓ : ℕ := 0
    let μ := nativeTorusLaw L D p
    let ν := Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval)
    let E (A : NativeTorusRows L D p) := countedNativeSmallTorusTranscript A e
    let P (x : nativeTorusSamples L D p) := nativeTorusBornMarginal (nativeTorusGaussianRows x) e
    let Q (x : nativeTorusSamples L D p) (h : Fin k → Fin p) :=
      ν.real {u | (E (nativeTorusGaussianRows x) u).run.1 = h}
    1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      SamplingEval (m := k) (p := p) Circuit.nativeRows id E ∧
      1 - η ≤ μ.real {x | finiteTV (Q x) (P x) ≤ ε} ∧
      (∀ᵐ x ∂μ, ∀ h, Q x h = P x h) ∧
      L / 2 ≤ ℓ + 1 ∧ (ℓ : ℝ) ≤ 1 + 8 / b * Real.log (c * X) ∧
      ∀ A u, ((E A u).run.2.toAdd : ℝ) ≤
        (6 * (p : ℝ) + 26) * c ^ a * Y * X ^ (2 * a) := by
  intro R C θ b c a Y X ℓ μ ν E P Q
  obtain ⟨_, hPerc, hC, hθ, hθ', hradius, hbudget⟩ :=
    parameters hk (NeZero.pos L) hD hp hr hs hs₁ ht hc hl hu hε hε₁ hη hη₁
  obtain ⟨hSmall, hRadius, hTV, hLaw, hCost⟩ :=
    bornSparseSampling_smallTorus hk e hL hD hp hs hs₁ ht hε hε₁ hη hη₁ hc hPerc
  refine ⟨hC, hθ, hθ', Circuit.smallSampler hD.ne' hp e, hTV, ?_, hSmall, hRadius.trans hradius,
    fun A u ↦ (hCost A u).trans hbudget⟩
  filter_upwards [hLaw] with x hx
  intro h
  have hP : 0 ≤ P x h := by
    unfold P nativeTorusBornMarginal
    apply div_nonneg
    · unfold nativeBornHistoryWeight
      exact Finset.sum_nonneg fun _ _ ↦ by
        split
        · exact Complex.normSq_nonneg _
        · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  exact (congrArg ENNReal.toReal (hx h)).trans (ENNReal.toReal_ofReal hP)

/-- An empty history is evaluated by the native sampler on every torus,
including self-bonds and parallel bonds. No logarithm of zero is used. -/
theorem empty (e : Fin 0 ↪ TorusVertex L L) (hD : 0 < D) (hp : 1 < p) :
    let μ := nativeTorusLaw L D p
    let ν := Measure.pi fun _ : Fin 0 ↦ (volume : Measure unitInterval)
    let E (A : NativeTorusRows L D p) := countedNativeSmallTorusTranscript A e
    let Q (A : NativeTorusRows L D p) (h : Fin 0 → Fin p) :=
      ν.real {u | (E A u).run.1 = h}
    SamplingEval (m := 0) (p := p) Circuit.nativeRows id E ∧
      (∀ A h, Q A h = 1) ∧
      (∀ᵐ x ∂μ, finiteTV (Q (nativeTorusGaussianRows x))
        (nativeTorusBornMarginal (nativeTorusGaussianRows x) e) = 0) ∧
      ∀ A u, (E A u).run.2.toAdd = 0 := by
  intro μ ν E Q
  refine ⟨Circuit.smallSampler hD.ne' hp e, ?_, ?_, fun _ _ ↦ rfl⟩
  · intro A h
    have hSet : {u | (E A u).run.1 = h} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    dsimp only [Q]
    rw [hSet]
    simp [ν]
  · filter_upwards [nativeTorusSquaredNorm_ae_pos (L := L) hD (NeZero.pos p)] with x hx
    exact countedNativeSmallTorusTranscript_tv (nativeTorusGaussianRows x) e hx.ne'

end SparseRates

end PEPSProofs.ReadoutBorn

#print axioms PEPSProofs.ReadoutBorn.SparseRates.interval
#print axioms PEPSProofs.ReadoutBorn.SparseRates.round_up
#print axioms PEPSProofs.ReadoutBorn.SparseRates.compare_rate
#print axioms PEPSProofs.ReadoutBorn.SparseRates.compare_budgets
#print axioms PEPSProofs.ReadoutBorn.SparseRates.parameters
#print axioms PEPSProofs.ReadoutBorn.SparseRates.decay
#print axioms PEPSProofs.ReadoutBorn.SparseRates.success_event
#print axioms PEPSProofs.ReadoutBorn.SparseRates.sparse_real
#print axioms PEPSProofs.ReadoutBorn.SparseRates.small_real
#print axioms PEPSProofs.ReadoutBorn.SparseRates.empty
