import PEPSProofs.CheckerboardAdaptiveSampling

/-! Counted execution of the adaptive ball sampler on its realized branch. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_bind run_pure)

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardAdaptiveProtocol

open SequentialSampling (normalizedMass transcript stoppedRecord recordMass finiteTV)

variable {L D p m : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]
variable {color : Set (TorusVertex L L)} (Q : CheckerboardAdaptiveProtocol (TorusVertex L L) p m color)

/-- After a stop there is no rotation or ball contraction. A constant
vector supplies any dummy draws that will be discarded from the record. -/
def conditionalArithmetic (A : SquareTorusRows L D p) (r t : ℕ)
    (h : Fin t → Fin p) : Arithmetic (Vector ℝ p) := by
  classical
  exact if ht : t < m then if hl : checkerboardProtocolLive Q.stop h then do
    let W := fun v ↦ denseBathBasisUnitary (Q.bases ht h hl v)
    let rot ← denseBathBasisRowsArithmetic W A
    checkerboardConditionalArithmetic rot (Q.sites ht h hl) r t h
    else pure (Vector.ofFn fun _ ↦ (p : ℝ)⁻¹)
    else pure (Vector.ofFn fun _ ↦ (p : ℝ)⁻¹)

omit [NeZero p] in
theorem run_conditionalArithmetic (A : SquareTorusRows L D p) (r t : ℕ)
    (h : Fin t → Fin p) (hD : D ≠ 0) :
    let out := (Q.conditionalArithmetic A r t h).run
    out.1 = Vector.ofFn (Q.kernel A (some r) t h) ∧
      out.2.toAdd ≤ denseBathBasisRowsCount L D p + p * (checkerboardBallCount L D p r + 2) := by
  classical
  dsimp only
  have hUniform : normalizedMass (fun _ : Fin p ↦ (1 : ℝ)) = (fun _ ↦ (p : ℝ)⁻¹) := by
    funext a
    simp [normalizedMass]
  by_cases ht : t < m
  · by_cases hl : checkerboardProtocolLive Q.stop h
    · simp only [conditionalArithmetic, dite_eq_left ht, dite_eq_left hl, run_bind,
        run_denseBathBasisRowsArithmetic, kernel, weights, rotatedRows]
      rw [run_checkerboardConditionalArithmetic _ _ hD r (Nat.lt_succ_self t) h]
      exact ⟨rfl, le_rfl⟩
    · simp only [conditionalArithmetic, dite_eq_left ht, dite_eq_right hl, run_pure, kernel,
        weights, hUniform, true_and]
      exact Nat.zero_le _
  · simp only [conditionalArithmetic, dite_eq_right ht, run_pure, kernel, weights, hUniform, true_and]
    exact Nat.zero_le _

/-- The stopped outcome record determines all sites and bases by replaying
the fixed protocol on those outcomes. Only the realized branch is sampled. -/
def countedRun (A : SquareTorusRows L D p) (r : ℕ) (u : Fin m → unitInterval) :
    Arithmetic (Σ t : Fin (m + 1), Fin t.val → Fin p) := do
  let outcomes ← countedCategoricalTranscript (Q.conditionalArithmetic A r) m u
  pure (stoppedRecord Q.stop outcomes)

theorem countedRun_cost (A : SquareTorusRows L D p) (r : ℕ) (hD : 2 ≤ D)
    (u : Fin m → unitInterval) :
    (Q.countedRun A r u).run.2.toAdd ≤
      m * (denseBathBasisRowsCount L D p + p * ((3 * p + 10) * D ^ (16 * r + 808) + 4)) := by
  let C := denseBathBasisRowsCount L D p + p * (checkerboardBallCount L D p r + 2)
  have hCond (n : ℕ) (_ : n < m) (h : Fin n → Fin p) :
      (Q.conditionalArithmetic A r n h).run.2.toAdd ≤ C :=
    (Q.run_conditionalArithmetic A r n h (by omega : D ≠ 0)).2
  have hRun := countedCategoricalTranscript_cost (Q.conditionalArithmetic A r) m C hCond m le_rfl u
  have hN := checkerboardBallCount_le (p := p) (NeZero.pos L) hD r
  simp only [countedRun, run_bind, run_pure]
  refine hRun.trans (Nat.mul_le_mul_left m ?_)
  calc
    C + 2 * p = denseBathBasisRowsCount L D p + p * (checkerboardBallCount L D p r + 4) := by
      dsimp only [C]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.add_le_add_right hN 4)) _

/-- The stopped probability of the counted executable agrees with the
stopped ball law. -/
theorem countedRun_record_law (A : SquareTorusRows L D p) (r : ℕ) (hD : D ≠ 0)
    (hPos : ∀ t h a, 0 < Q.weights A (some r) t h a) (s : Σ t : Fin (m + 1), Fin t.val → Fin p) :
    (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).real
        {u | (Q.countedRun A r u).run.1 = s} =
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel A (some r)) m) s := by
  let Y := Q.kernel A (some r)
  have hK (n : ℕ) (_ : n < m) (h : Fin n → Fin p) :
      ((Q.conditionalArithmetic A r n h).run).1 = Vector.ofFn (Y n h) :=
    (Q.run_conditionalArithmetic A r n h hD).1
  have hValue (u : Fin m → unitInterval) :
      (Q.countedRun A r u).run.1 = stoppedRecord Q.stop (categoricalTranscript Y m u) := by
    simp only [countedRun, run_bind, run_pure,
      countedCategoricalTranscript_value _ _ m hK m le_rfl u]
  simp_rw [hValue]
  exact categoricalTranscript_record_law Y
    (fun t h a ↦ (SequentialSampling.normalizedMass_pos _ (hPos t h) a).le)
    (fun t h ↦ SequentialSampling.sum_normalizedMass _ (hPos t h)) (stoppedRecord Q.stop) s

/-- The adaptive counted sampler approximates the true stopped Born law
under the uniform expected one-step TV estimate. -/
theorem countedRun_bad_measure_le {r : ℕ} {B ε η : ℝ} (hD : D ≠ 0) (hB : 0 ≤ B)
    (hε : 0 < ε) (hBudget : (m : ℝ) * B ≤ ε * η)
    (hBound : CheckerboardBallStepBound L D p color r B) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let P (z : gaussianGraphSamples G D p) :=
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) none) m)
    let R (z : gaussianGraphSamples G D p) (s : Σ t : Fin (m + 1), Fin t.val → Fin p) :=
      (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).real
        {u | (Q.countedRun (gaussianGraphRows z) r u).run.1 = s}
    μ.real {z | ε < finiteTV (P z) (R z)} ≤ η := by
  intro G μ P R
  let A (z : gaussianGraphSamples G D p) :=
    recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) (some r)) m)
  have hLaw : R =ᵐ[μ] A := by
    filter_upwards [Q.weights_ae_pos (some r) hD (NeZero.ne p)] with z hz
    funext s
    exact Q.countedRun_record_law (gaussianGraphRows z) r hD hz s
  have hSet : {z | ε < finiteTV (P z) (R z)} =ᵐ[μ] {z | ε < finiteTV (P z) (A z)} := by
    filter_upwards [hLaw] with z hz
    simp only [hz]
  rw [measureReal_def, measure_congr hSet, ← measureReal_def]
  exact Q.stoppedLaw_bad_measure_le hD hB hε hBudget hBound

/-- The exponential true-history TV estimate supplies a logarithmic
ball radius and a polynomial cost for the actual adaptive sampler. -/
theorem countedRun_of_exponential_error (hD : 2 ≤ D) (hDepth : m ≤ L * L)
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let N := L * L
    let θ := Real.exp (-β)
    let K := C * Real.exp β
    let r := sharpSparseSamplingRadius L 1 1 K θ ε η
    let a := 32 * Real.log D / β
    let P (z : gaussianGraphSamples G D p) :=
      recordMass (stoppedRecord Q.stop) (transcript (Q.kernel (gaussianGraphRows z) none) m)
    let R (z : gaussianGraphSamples G D p) (s : Σ t : Fin (m + 1), Fin t.val → Fin p) :=
      (Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval)).real
        {u | (Q.countedRun (gaussianGraphRows z) r u).run.1 = s}
    (checkerboardUseBall L r → CheckerboardBallStepBound L D p color r (C * θ ^ r)) →
    μ.real {z | ε < finiteTV (P z) (R z)} ≤ η ∧
      (r : ℝ) ≤ 1 + 2 / β * Real.log (prefixRadiusFactor K β * (N : ℝ) ^ 2 / (ε * η)) ∧
      ∀ (A : SquareTorusRows L D p) u, ((Q.countedRun A r u).run.2.toAdd : ℝ) ≤
        (m : ℝ) * (denseBathBasisRowsCount L D p + p * ((3 * p + 10) *
          (((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
            ((N : ℝ) ^ 2 / (ε * η)) ^ a) + 4)) := by
  intro G μ N θ K r a P R hErr
  have hD₀ : D ≠ 0 := by omega
  have hθ : 0 < θ := Real.exp_pos _
  have hθ₁ : θ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)
  have hK : 0 < K := mul_pos hC (Real.exp_pos _)
  have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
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
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hDepth).trans hNN) hB).trans ?_
    have hNNB := mul_nonneg (sq_nonneg (N : ℝ)) hB
    linarith only [hBudget₀, hNNB]
  have hStep : CheckerboardBallStepBound L D p color r (C * θ ^ r) := by
    by_cases hb : checkerboardUseBall L r
    · exact hErr hb
    · intro H v _ _ _
      simpa only [checkerboardBallMask, ite_eq_right hb, checkerboardFrozenHistoryError, finiteTV,
        sub_self, abs_zero, Finset.sum_const_zero, zero_div, mul_zero, integral_zero] using hB
  refine ⟨Q.countedRun_bad_measure_le hD₀ hB hε hBudget hStep, ?_, ?_⟩
  · rw [hRad]
    simpa only [Nat.cast_pow] using prefixRadius_le_log_bound (pow_pos hN 2) hK hβ hε hε₁ hη hη₁
  · intro A u
    have hCost := Q.countedRun_cost A r hD u
    have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hPow : (D : ℝ) ^ (16 * r + 808) ≤
        ((D : ℝ) ^ (824 : ℕ) * prefixRadiusFactor K β ^ a) *
          ((N : ℝ) ^ 2 / (ε * η)) ^ a := by
      rw [hRad]
      have hPow₀ := prefix_radius_power_le (pow_pos hN 2) hK hβ hε hε₁ hη hη₁ hD₁ 16 808
      norm_num [a] at hPow₀ ⊢
      exact hPow₀
    calc
      _ ≤ (m : ℝ) * (denseBathBasisRowsCount L D p + p * ((3 * p + 10) * (D : ℝ) ^ (16 * r + 808) + 4)) := by
        exact_mod_cast hCost
      _ ≤ _ := by gcongr

end PEPSProofs.ReadoutBorn.CheckerboardAdaptiveProtocol
