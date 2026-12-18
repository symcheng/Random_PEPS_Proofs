import PEPSProofs.BornTiltCrossRatioDecay
import PEPSProofs.BornSparseSamplingProbability

/-! The sharp Born-tilt decay supplies the analytic premise of the
actual torus sampler. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass transcript)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

/-- Choose an interior point of the allowed percolation comparison interval. -/
def bornTiltReferenceWeight (D p r : ℕ) (s : ℝ) : ℝ :=
  (bornTiltInflatedInteriorWeight D p r s + (1 - bornTiltInflatedRingWeight D p r s)) / 2

private theorem bornTiltReferenceWeight_bounds {D p r : ℕ} {s : ℝ}
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    bornTiltInflatedInteriorWeight D p r s < bornTiltReferenceWeight D p r s ∧
      bornTiltReferenceWeight D p r s ≤ 1 - bornTiltInflatedRingWeight D p r s := by
  have h : bornTiltInflatedInteriorWeight D p r s + bornTiltInflatedRingWeight D p r s < 1 := by
    simpa only [bornTiltInflatedInteriorWeight, bornTiltInflatedRingWeight, mul_add] using hPerc
  unfold bornTiltReferenceWeight
  constructor <;> linarith

/-- Apply the general graph estimate to every candidate outcome at every
true ordered Born history on the torus. -/
theorem sharpSparseCrossRatioDecay_of_bornTiltCondition {k : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hD : 0 < D) (hp : 1 < p) {r : ℕ} (hr : 2 ≤ r)
    (hSep : ∀ i j : Fin k, i ≠ j → r ≤ (torusGraph L L).dist (e i) (e j))
    {s t : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤) (hc' : bornTiltSkippedCost D p s < ⊤)
    (hc₁ : bornTiltSharpCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    sharpSparseCrossRatioDecay e D p (bornTiltCrossRatioLogConstant D p r s t)
      (bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)) := by
  classical
  intro n hn h a
  dsimp only
  let prev := sharpOrderedPrefix e hn.le
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  let H := reportedSites prev
  let K := reportedSites next
  intro U hKU v w hvw hv hw
  have hHK : H ⊆ K := sharpOrderedPrefix_sites_succ e (Nat.succ_le_of_lt hn)
  have hSepK : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → r ≤ (torusGraph L L).dist i j := by
    intro i hi j hj hne
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
    exact hSep _ _ (fun he ↦ hne (congrArg e he))
  have hRef := bornTiltReferenceWeight_bounds hPerc
  exact bornDefectCrossRatio_log_le_geometric_rate hD hp H K
    (sharpOrderedLabels prev h) (sharpOrderedLabels next (Fin.snoc h a))
    U v w hvw hv hw hHK hKU hs hs₁ ht hc hc' hc₁ (by omega) hSepK hRef.1 hRef.2

/-- Original Gaussian failure probability for the actual sequential
sampler under the paper's Born percolation condition. -/
theorem bornSparseSampling_probability {k : ℕ} (e : Fin k ↪ TorusVertex L L)
    (hD : 0 < D) (hp : 1 < p) {r : ℕ} (hr : 2 ≤ r)
    (hSep : ∀ i j : Fin k, i ≠ j → r ≤ (torusGraph L L).dist (e i) (e j))
    {s t ε η : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hε : 0 < ε) (hη : 0 < η)
    (hc : bornTiltOrdinaryCost D p s < ⊤) (hc' : bornTiltSkippedCost D p s < ⊤)
    (hc₁ : bornTiltSharpCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    let C := bornTiltCrossRatioLogConstant D p r s t
    let θ := bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s)
    let radius := sharpSparseSamplingRadius L p k C θ ε η
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let P (z : gaussianGraphSamples (torusGraph L L) D p) :=
      sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples (torusGraph L L) D p) :=
      transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e radius i h)) k
    μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η := by
  intro C θ radius μ P Q
  let x := bornTiltInflatedInteriorWeight D p r s
  let x' := bornTiltReferenceWeight D p r s
  have hxx' : x < x' := (bornTiltReferenceWeight_bounds hPerc).1
  have hγ := zero_lt_one.trans_le (bornTiltMeasuredMultiplier_ge_one D p s)
  have hx : 0 < x := mul_pos (Real.rpow_pos_of_pos hγ _)
    (bornTiltInteriorWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc)
  have hx' : 0 < x' := hx.trans hxx'
  have hExp : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (div_pos hx hx') _
  have hθ₁ : θ < 1 := Real.rpow_lt_one (div_nonneg hx.le hx'.le) ((div_lt_one hx').mpr hxx') hExp
  have hC : 0 < C := by
    unfold C bornTiltCrossRatioLogConstant bornTiltInflatedPrefactor bornTiltSupportPrefactor
    positivity
  exact sharpSparseSampling_radius_bad_measure_le e hD.ne' (zero_lt_one.trans hp).ne'
    hC hθ hθ₁ hε hη (sharpSparseCrossRatioDecay_of_bornTiltCondition e hD hp hr hSep hs hs₁ ht hc hc' hc₁ hPerc)


/-- Finite sums, products, and quotients make the sampler's total
variation error measurable on the instance space. -/
theorem measurable_bornSparseSamplingTV {k : ℕ} (e : Fin k ↪ TorusVertex L L) (radius : ℕ) :
    Measurable (fun z : gaussianGraphSamples (torusGraph L L) D p ↦
      finiteTV (sharpOrderedHistoryMass (gaussianGraphRows z) e)
        (transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e radius i h)) k)) := by
  let Ω := gaussianGraphSamples (torusGraph L L) D p
  let P (z : Ω) := sharpOrderedHistoryMass (gaussianGraphRows z) e
  let W (z : Ω) (n : ℕ) (h : Fin n → Fin p) :=
    sharpSparseOrderedWeight (gaussianGraphRows z) e radius n h
  let Q (z : Ω) (n : ℕ) := transcript (fun i h ↦ normalizedMass (W z i h)) n
  have hP (h : Fin k → Fin p) : Measurable fun z ↦ P z h :=
    (measurable_gaussianGraph_bornTiltWeight (reportedSites e) Finset.univ (sharpOrderedLabels e h)).div_const _
  have hW (n : ℕ) (h : Fin n → Fin p) (a : Fin p) : Measurable fun z ↦ W z n h a := by
    by_cases hn : n < k
    · simp only [W, sharpSparseOrderedWeight, dite_eq_left hn]
      exact measurable_gaussianGraph_bornSharpSparseOrderedEstimate _ _ _
    · simp only [W, sharpSparseOrderedWeight, dite_eq_right hn]
      exact measurable_const
  have hConditional (n : ℕ) (h : Fin n → Fin p) (a : Fin p) :
      Measurable fun z ↦ normalizedMass (W z n h) a := by
    exact (hW n h a).div (Finset.measurable_fun_sum _ fun b _ ↦ hW n h b)
  have hQ (n : ℕ) (h : Fin n → Fin p) : Measurable fun z ↦ Q z n h := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (ih (Fin.init h)).mul (hConditional n (Fin.init h) (h (Fin.last n)))
  change Measurable fun z ↦ finiteTV (P z) (Q z k)
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ fun a _ ↦ continuous_abs.measurable.comp ((hP a).sub (hQ k a))

/-- The upper bound on the actual failure event gives a lower probability
bound on the measurable success event. -/
theorem bornSparseSampling_good_measure_ge {k : ℕ} (e : Fin k ↪ TorusVertex L L)
    (radius : ℕ) (ε η : ℝ) :
    let μ := gaussianGraphLaw (torusGraph L L) D p
    let P (z : gaussianGraphSamples (torusGraph L L) D p) :=
      sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples (torusGraph L L) D p) :=
      transcript (fun i h ↦ normalizedMass (sharpSparseOrderedWeight (gaussianGraphRows z) e radius i h)) k
    μ.real {z | ε < finiteTV (P z) (Q z)} ≤ η →
      1 - η ≤ μ.real {z | finiteTV (P z) (Q z) ≤ ε} := by
  intro μ P Q h
  have hBad : MeasurableSet {z | ε < finiteTV (P z) (Q z)} :=
    measurableSet_lt measurable_const (measurable_bornSparseSamplingTV e radius)
  have hGood : {z | finiteTV (P z) (Q z) ≤ ε} = {z | ε < finiteTV (P z) (Q z)}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hGood, measureReal_compl hBad]
  have hOne : μ.real Set.univ = 1 := by simp [μ]
  rw [hOne]
  exact sub_le_sub_left h _

/-- The manuscript's geometric rate cannot be smaller than the inverse
physical dimension. This absorbs the fixed powers of the bond dimension
in the polynomial bound for all sampling operations. -/
theorem bornTiltCrossRatioRate_ge_inv_phys (hD : 0 < D) (hp : 1 < p)
    {r : ℕ} {s t : ℝ} (hs : 0 < s) (hs₁ : s < 1) (ht : 1 < t)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) :
    (p : ℝ)⁻¹ ≤ bornTiltCrossRatioRate D p r s t (bornTiltReferenceWeight D p r s) := by
  let x := bornTiltInflatedInteriorWeight D p r s
  let x' := bornTiltReferenceWeight D p r s
  let θ₀ := bornTiltInflatedRingWeight D p r s
  let q := x / x'
  let o := bornSupportTreeMessage D p / (p : ℝ)
  let c := (bornTiltOrdinaryCost D p s).toReal
  let l := bornTiltHolderExponent s
  have hp₀ := zero_lt_one.trans hp
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hpInv : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hpR)
  have hpInv₁ : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpR.le
  have hl : 0 < l := div_pos (by norm_num) (by linarith)
  have ho : (p : ℝ)⁻¹ ≤ o := by
    simpa only [one_div] using
      div_le_div_of_nonneg_right (one_le_bornSupportTreeMessage (Nat.cast_nonneg D) p) (Nat.cast_nonneg p)
  have ht₁ : s / 2 ≤ 1 := by linarith
  have hoPower : (p : ℝ)⁻¹ ≤ o ^ (s / 2) :=
    ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hpInv hpInv₁ ht₁)).trans
      (Real.rpow_le_rpow hpInv.le ho (by positivity))
  have hcPower : 1 ≤ c ^ l⁻¹ :=
    Real.one_le_rpow (bornTiltOrdinaryCost_toReal_ge_one hD hp₀ hs hs₁ hc) (inv_nonneg.mpr hl.le)
  have hx₀ : (p : ℝ)⁻¹ ≤ bornTiltInteriorWeight D p s :=
    hoPower.trans (le_mul_of_one_le_right (Real.rpow_nonneg (hpInv.le.trans ho) _) hcPower)
  have hγ := bornTiltMeasuredMultiplier_ge_one D p s
  have hx : (p : ℝ)⁻¹ ≤ x := hx₀.trans
    (le_mul_of_one_le_left (hpInv.le.trans hx₀) (Real.one_le_rpow hγ (by positivity)))
  obtain ⟨hLt, hRef⟩ := bornTiltReferenceWeight_bounds hPerc
  have hx'_pos : 0 < x' := (hpInv.trans_le hx).trans hLt
  have hθ₀ : 0 ≤ θ₀ := mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hγ) _)
    (bornTiltRingWeight_pos hD hp₀ hs hs₁ hc).le
  have hx'₁ : x' ≤ 1 := hRef.trans (sub_le_self _ hθ₀)
  have hq : x ≤ q := (le_div_iff₀ hx'_pos).mpr (mul_le_of_le_one_right (hpInv.le.trans hx) hx'₁)
  have hq₀ : 0 < q := hpInv.trans_le (hx.trans hq)
  have hq₁ : q ≤ 1 := ((div_lt_one hx'_pos).mpr hLt).le
  have hExp₁ : 1 - 1 / t ≤ 1 := sub_le_self _ (by positivity)
  exact (hx.trans hq).trans
    ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁ hExp₁))

theorem bornTiltCrossRatioLogConstant_ge_one (hD : 0 < D) (hp : 1 < p)
    {r : ℕ} {s t : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hc : bornTiltOrdinaryCost D p s < ⊤) :
    1 ≤ bornTiltCrossRatioLogConstant D p r s t := by
  have hγ := zero_lt_one.trans_le (bornTiltMeasuredMultiplier_ge_one D p s)
  have hx : 0 < bornTiltInflatedInteriorWeight D p r s := mul_pos (Real.rpow_pos_of_pos hγ _)
    (bornTiltInteriorWeight_pos hD (zero_lt_one.trans hp) hs hs₁ hc)
  unfold bornTiltCrossRatioLogConstant
  dsimp only
  apply le_add_of_nonneg_left
  unfold bornTiltInflatedPrefactor bornTiltSupportPrefactor
  positivity


/-- Compare the explicit radius factor with the paper's
inverse squared gap in the geometric rate. -/
theorem bornSparseSamplingRadiusFactor_le {C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    prefixRadiusFactor C (-Real.log θ) ≤ 24 * C / (1 - θ) ^ 2 := by
  let δ := 1 - θ
  let β := -Real.log θ
  have hδ : 0 < δ := sub_pos.mpr hθ₁
  have hδ₁ : δ ≤ 1 := sub_le_self _ hθ.le
  have hβ : δ ≤ β := by dsimp [δ, β]; linarith [Real.log_le_sub_one_of_pos hθ]
  have hC₀ := zero_le_one.trans hC
  have hExp : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hDen : δ ≤ Real.exp 1 * β := hβ.trans (le_mul_of_one_le_left (hδ.le.trans hβ) hExp)
  have hInv : 8 / (Real.exp 1 * β) ≤ 8 / δ := div_le_div_of_nonneg_left (by norm_num) hδ hDen
  have hFour : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hSquare : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  have hTail : 24 * C / δ ≤ 24 * C / δ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hSquare
  unfold prefixRadiusFactor
  change max 1 (2 * C * (4 + 8 / (Real.exp 1 * β))) ≤ 24 * C / δ ^ 2
  apply max_le
  · calc
      (1 : ℝ) ≤ 24 * C := by linarith
      _ ≤ 24 * C / δ := (le_div_iff₀ hδ).mpr
        (mul_le_of_le_one_right (by positivity : 0 ≤ 24 * C) hδ₁)
      _ ≤ _ := hTail
  · calc
      _ ≤ 2 * C * (4 / δ + 8 / δ) :=
        mul_le_mul_of_nonneg_left (add_le_add hFour hInv) (by positivity)
      _ = 24 * C / δ := by ring
      _ ≤ _ := hTail

/-- The percolation criterion rules out bond dimension one. -/
theorem two_le_bondDim_of_bornTiltCondition (hD : 0 < D) (hp : 1 < p)
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hc : bornTiltOrdinaryCost D p s < ⊤)
    (hPerc : bornTiltMeasuredMultiplier D p s ^ (2 / (r : ℝ)) *
      (bornTiltInteriorWeight D p s + bornTiltRingWeight D p s) < 1) : 2 ≤ D := by
  by_contra! h
  have hD₁ : D = 1 := by omega
  subst D
  have hp₀ := zero_lt_one.trans hp
  have hl : 0 < bornTiltHolderExponent s := div_pos (by norm_num) (by linarith)
  have hMax : 1 ≤ max (bornTiltOrdinaryCost 1 p s).toReal (bornTiltSkippedCost 1 p s).toReal :=
    (bornTiltOrdinaryCost_toReal_ge_one Nat.one_pos hp₀ hs hs₁ hc).trans (le_max_left _ _)
  have hRing : 1 ≤ bornTiltRingWeight 1 p s := by
    simpa only [bornTiltRingWeight, Nat.cast_one, inv_one, Real.one_rpow, one_mul] using
      Real.one_le_rpow hMax (inv_nonneg.mpr hl.le)
  have hx := (bornTiltInteriorWeight_pos Nat.one_pos hp₀ hs hs₁ hc).le
  have hTotal := hRing.trans (le_add_of_nonneg_left hx)
  have hγ : 1 ≤ bornTiltMeasuredMultiplier 1 p s ^ (2 / (r : ℝ)) :=
    Real.one_le_rpow (bornTiltMeasuredMultiplier_ge_one _ _ _) (by positivity)
  have hge := hTotal.trans (le_mul_of_one_le_left (zero_le_one.trans hTotal) hγ)
  exact (not_lt_of_ge hge) hPerc

end PEPSProofs.ReadoutBorn
