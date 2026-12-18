import PEPSProofs.CheckerboardBallSampling
import PEPSProofs.CheckerboardFrozenHistory

/-! The probability estimate for counted checkerboard ball sampling,
given the total expected true-prefix error at each measurement. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (finiteTV normalizedMass recordMass transcript)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

omit [NeZero L] [Fact (1 < L)] in
private theorem checkerboardPrefix_castSucc {m n : ℕ} (e : Fin m ↪ TorusVertex L L)
    (hn : n < m) :
    Fin.castSuccEmb.trans (sharpOrderedPrefix e (Nat.succ_le_of_lt hn)) =
      sharpOrderedPrefix e hn.le := by
  apply Function.Embedding.ext
  intro j
  rfl

omit [NeZero L] [Fact (1 < L)] in
theorem checkerboardPrefix_fresh {m n : ℕ} (e : Fin m ↪ TorusVertex L L)
    (hn : n < m) : e ⟨n, hn⟩ ∉ reportedSites (sharpOrderedPrefix e hn.le) := by
  rw [← checkerboardPrefix_castSucc e hn]
  exact last_not_mem_reportedSites (sharpOrderedPrefix e (Nat.succ_le_of_lt hn))

private theorem checkerboardCandidateRows_eq_frozen {m n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (hn : n < m) (h : Fin n → Fin p) (b : Fin p) :
    denseBathCandidateRows A e hn h b =
      bornDefectRows
        (bornDefectRows A (reportedSites (sharpOrderedPrefix e hn.le))
          (sharpOrderedLabels (sharpOrderedPrefix e hn.le) h)) {e ⟨n, hn⟩} (fun _ ↦ b) := by
  unfold denseBathCandidateRows
  dsimp only
  rw [bornDefectRows_ordered_snoc]
  rw [checkerboardPrefix_castSucc e hn]
  rfl

/-- The true prefix mass times the one-step TV is the corresponding
unordered frozen-history error for that same prescription. -/
theorem checkerboardOrderedStep_eq_frozen {m n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin m ↪ TorusVertex L L) (r : ℕ) (hn : n < m) (h : Fin n → Fin p) :
    sharpOrderedHistoryMass A (sharpOrderedPrefix e hn.le) h *
        finiteTV (normalizedMass (sharpOrderedWeight A e n h))
          (normalizedMass (checkerboardOrderedWeight A e r n h)) =
      checkerboardFrozenHistoryError A (reportedSites (sharpOrderedPrefix e hn.le))
        (sharpOrderedLabels (sharpOrderedPrefix e hn.le) h) (e ⟨n, hn⟩)
        (checkerboardBallMask (e ⟨n, hn⟩) r) := by
  have hFull (b : Fin p) :
      sharpOrderedWeight A e n h b =
        checkerboardFrozenWeight A (reportedSites (sharpOrderedPrefix e hn.le))
          (sharpOrderedLabels (sharpOrderedPrefix e hn.le) h) (e ⟨n, hn⟩) Finset.univ b := by
    rw [sharpOrderedWeight, dite_eq_left hn]
    change partialContraction (denseBathCandidateRows A e hn h b) Finset.univ = _
    rw [checkerboardCandidateRows_eq_frozen]
    rfl
  have hBall (b : Fin p) :
      checkerboardOrderedWeight A e r n h b =
        checkerboardFrozenWeight A (reportedSites (sharpOrderedPrefix e hn.le))
          (sharpOrderedLabels (sharpOrderedPrefix e hn.le) h) (e ⟨n, hn⟩)
          (checkerboardBallMask (e ⟨n, hn⟩) r) b := by
    simp only [checkerboardOrderedWeight, dite_eq_left hn,
      checkerboardCandidateRows_eq_frozen A e hn, checkerboardFrozenWeight]
  rw [funext hFull, funext hBall]
  rfl

variable [Fact (2 < L)] [NeZero p]

/-- For any fixed measurement order and deterministic record processing,
the counted sampler obeys the failure budget supplied by the local
Born-weighted error estimate. -/
theorem countedCheckerboardTranscript_bad_measure_le {m : ℕ} {Record : Type*}
    [Fintype Record] [DecidableEq Record] (e : Fin m ↪ TorusVertex L L)
    (f : (Fin m → Fin p) → Record) (r : ℕ) (hD : D ≠ 0)
    {B ε η : ℝ} (hε : 0 < ε) (hBudget : (m : ℝ) * B ≤ ε * η) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Q (z : gaussianGraphSamples G D p) (h : Fin m → Fin p) :=
      ((Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval))
        {u | (countedCheckerboardTranscript (gaussianGraphRows z) e r u).run.1 = h}).toReal
    (∀ i : Fin m,
      let H := reportedSites (sharpOrderedPrefix e i.isLt.le)
      let F (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
        checkerboardFrozenHistoryError (gaussianGraphRows z) H h (e i) (checkerboardBallMask (e i) r)
      (∀ h, Integrable (F h) μ) ∧ (∫ z, ∑ h, F h z ∂μ) ≤ B) →
    μ.real {z | ε < finiteTV (recordMass f (P z)) (recordMass f (Q z))} ≤ η := by
  intro G μ P Q hMoment
  let W (z : gaussianGraphSamples G D p) (n : ℕ) (h : Fin n → Fin p) :=
    normalizedMass (sharpOrderedWeight (gaussianGraphRows z) e n h)
  let Y (z : gaussianGraphSamples G D p) (n : ℕ) (h : Fin n → Fin p) :=
    normalizedMass (checkerboardOrderedWeight (gaussianGraphRows z) e r n h)
  have hAll : ∀ᵐ z ∂μ, ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hD (NeZero.ne p) H y
  have hP n (hn : n ≤ m) (h : Fin n → Fin p) :
      (fun z ↦ transcript (W z) n h) =ᵐ[μ]
        (fun z ↦ sharpOrderedHistoryMass (gaussianGraphRows z) (sharpOrderedPrefix e hn) h) := by
    filter_upwards [hAll] with z hz
    exact transcript_sharpOrderedWeight _ (NeZero.ne p) e hn h (fun H y ↦ hz H y Finset.univ)
  have hKernel : ∀ᵐ z ∂μ, (∀ t h a, 0 ≤ W z t h a) ∧
      (∀ t h a, 0 ≤ Y z t h a) ∧ (∀ t h, ∑ a, Y z t h a = 1) := by
    filter_upwards [hAll] with z hz
    have hw n h a : 0 < sharpOrderedWeight (gaussianGraphRows z) e n h a := by
      unfold sharpOrderedWeight
      split
      · exact hz _ _ _
      · exact zero_lt_one
    have hy := checkerboardOrderedWeight_pos (gaussianGraphRows z) e r hz
    exact ⟨fun n h a ↦ (SequentialSampling.normalizedMass_pos _ (hw n h) a).le,
      fun n h a ↦ (SequentialSampling.normalizedMass_pos _ (hy n h) a).le,
      fun n h ↦ SequentialSampling.sum_normalizedMass _ (hy n h)⟩
  have hQ : Q =ᵐ[μ] fun z ↦ transcript (Y z) m := by
    filter_upwards [hAll, hKernel] with z hz hK
    funext h
    exact (congrArg ENNReal.toReal (countedCheckerboardTranscript_law _ e r hD hz h)).trans
      (ENNReal.toReal_ofReal (SequentialSampling.transcript_nonneg _ hK.2.1 m h))
  have hStep (n : ℕ) (hn : n < m) (h : Fin n → Fin p) :
      let E z := transcript (W z) n h * finiteTV (W z n h) (Y z n h)
      Integrable E μ ∧ (∫ z, E z ∂μ) ≤ B / (p : ℝ) ^ n := by
    let i : Fin m := ⟨n, hn⟩
    let H := reportedSites (sharpOrderedPrefix e hn.le)
    let a := sharpOrderedLabels (sharpOrderedPrefix e hn.le) h
    let U := checkerboardBallMask (e i) r
    let E₀ (z : gaussianGraphSamples G D p) :=
      checkerboardFrozenHistoryError (gaussianGraphRows z) H a (e i) U
    have hEq : (fun z ↦ transcript (W z) n h * finiteTV (W z n h) (Y z n h)) =ᵐ[μ] E₀ := by
      filter_upwards [hP n hn.le h] with z hz
      change transcript (W z) n h = _ at hz
      rw [hz]
      exact checkerboardOrderedStep_eq_frozen (gaussianGraphRows (G := G) (D := D) (p := p) z) e r hn h
    have hLocal := hMoment i
    have hCount : H.card = n := by simp [H, reportedSites]
    refine ⟨(hLocal.1 a).congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq, ← hCount]
    exact checkerboardFrozenHistoryError_integral_le H a (e i)
      (checkerboardPrefix_fresh e hn) U hLocal.1 hLocal.2
  have hBad := SequentialSampling.adaptiveTranscript_bad_measure_le μ W Y f hKernel hε hBudget hStep
  have he : sharpOrderedPrefix e (le_refl m) = e := by
    apply Function.Embedding.ext
    intro j
    rfl
  refine le_trans ?_ hBad
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hQ, ae_all_iff.mpr (hP m (le_refl m))] with z hzQ hzP
  have heP : transcript (W z) m = P z := by
    funext h
    simpa only [he, P] using hzP h
  intro hz
  simpa only [heP, ← hzQ] using hz

/-- Given exponential decay in the ball radius for actual true-prefix
errors, a logarithmic radius suffices and the counted cost is polynomial
in the torus size and the inverse error and failure tolerances. -/
theorem countedCheckerboardTranscript_of_exponential_error {m : ℕ} {Record : Type*}
    [Fintype Record] [DecidableEq Record] (e : Fin m ↪ TorusVertex L L)
    (f : (Fin m → Fin p) → Record) (hD : 2 ≤ D)
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let θ := Real.exp (-β)
    let K := C * Real.exp β
    let N := L * L
    let r := sharpSparseSamplingRadius L 1 1 K θ ε η
    let a := 32 * Real.log D / β
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Run (A : SquareTorusRows L D p) (u : Fin m → unitInterval) :=
      (countedCheckerboardTranscript A e r u).run
    let Q (z : gaussianGraphSamples G D p) (h : Fin m → Fin p) :=
      ((Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval))
        {u | (Run (gaussianGraphRows z) u).1 = h}).toReal
    (checkerboardUseBall L r → ∀ i : Fin m,
      let H := reportedSites (sharpOrderedPrefix e i.isLt.le)
      (∫ z, ∑ h : H → Fin p,
        checkerboardFrozenHistoryError (gaussianGraphRows z) H h (e i) (torusPrefixBall (e i) r)
        ∂μ) ≤ C * θ ^ r) →
    μ.real {z | ε < finiteTV (recordMass f (P z)) (recordMass f (Q z))} ≤ η ∧
      (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor K β * (N : ℝ) ^ 2 / (ε * η)) ∧
      ∀ A u, ((Run A u).2.toAdd : ℝ) ≤
        (m : ℝ) * p * ((3 * p + 10) *
          (((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
            ((N : ℝ) ^ 2 / (ε * η)) ^ a) + 4) := by
  intro G μ θ K N r a P Run Q hErr
  have hD₀ : D ≠ 0 := by omega
  have hθ : 0 < θ := Real.exp_pos _
  have hθ₁ : θ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)
  have hK : 0 < K := mul_pos hC (Real.exp_pos _)
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
  have hCard : m ≤ N := by
    simpa [N, TorusVertex] using Fintype.card_le_of_embedding e
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN.ne'
  have hB : 0 ≤ C * θ ^ r := (mul_pos hC (pow_pos hθ _)).le
  have hRad : r = prefixRadius (N ^ 2) K β ε η := by
    simp only [r, θ, N, sharpSparseSamplingRadius, one_mul, Real.log_exp, neg_neg]
  have hB' : K * θ ^ (r + 1) = C * θ ^ r := by
    rw [pow_succ]
    calc
      _ = (C * θ ^ r) * (Real.exp β * Real.exp (-β)) := by dsimp only [K, θ]; ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hBudget₀ := sharpSparseSamplingRadius_budget L 1 1 hK hθ hθ₁ hε hη
  have hBudget : (m : ℝ) * (C * θ ^ r) ≤ ε * η := by
    dsimp only at hBudget₀
    simp only [Nat.cast_one, mul_one] at hBudget₀
    change 2 * ((N : ℝ) ^ 2 * (K * θ ^ (r + 1))) ≤ ε * η at hBudget₀
    rw [hB'] at hBudget₀
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa only [pow_two, one_mul] using
        mul_le_mul_of_nonneg_right hN₁ (zero_le_one.trans hN₁)
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hCard).trans hNN) hB).trans ?_
    have hNNB := mul_nonneg (sq_nonneg (N : ℝ)) hB
    linarith only [hBudget₀, hNNB]
  refine ⟨countedCheckerboardTranscript_bad_measure_le e f r hD₀ hε hBudget ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      exact checkerboardFrozenHistoryError_integrable hD₀ _ h (e i)
        (checkerboardPrefix_fresh e i.isLt) _
    · by_cases hb : checkerboardUseBall L r
      · simpa only [checkerboardBallMask, ite_eq_left hb] using hErr hb i
      · simpa only [checkerboardBallMask, ite_eq_right hb, checkerboardFrozenHistoryError, finiteTV,
          sub_self, abs_zero, Finset.sum_const_zero, zero_div, mul_zero, integral_zero] using hB
  · rw [hRad]
    simpa only [Nat.cast_pow] using
      prefixRadius_le_log_bound (pow_pos hN 2) hK hβ hε hε₁ hη hη₁
  · intro A u
    have hCost := countedCheckerboardTranscript_cost A e r hD u
    have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hPow : (D : ℝ) ^ (16 * r + 808) ≤
        ((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
          ((N : ℝ) ^ 2 / (ε * η)) ^ a := by
      rw [hRad]
      have hPow₀ := prefix_radius_power_le (pow_pos hN 2) hK hβ hε hε₁ hη hη₁ hD₁ 16 808
      norm_num [a] at hPow₀ ⊢
      exact hPow₀
    calc
      _ ≤ (m : ℝ) * p * ((3 * p + 10) * (D : ℝ) ^ (16 * r + 808) + 4) := by exact_mod_cast hCost
      _ ≤ _ := by gcongr

end PEPSProofs.ReadoutBorn
