import PEPSProofs.BornSparseSamplingBudget
import PEPSProofs.TorusPrefixTheorem

/-! The dense profile sampler evaluates all candidate prefix weights using
the guarded torus estimator and draws from their normalized masses. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (normalizedMass transcript)
open TorusArithmetic (torusActivityCount torusEstimateCount torusEstimateCount_le)

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [NeZero p]

/-- The sharp physical rows for one candidate extension of the history. -/
def denseBathCandidateRows {k n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hn : n < k) (h : Fin n → Fin p) (a : Fin p) :
    SquareTorusRows L D p :=
  let next := sharpOrderedPrefix e (Nat.succ_le_of_lt hn)
  bornDefectRows A (reportedSites next) (sharpOrderedLabels next (Fin.snoc h a))

/-- The deterministic local estimate of a candidate full prefix weight. -/
def denseBathOrderedWeight {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r n : ℕ) (h : Fin n → Fin p) (a : Fin p) : ℝ :=
  if hn : n < k then torusPrefixEstimate (denseBathCandidateRows A e hn h a) r else 1

def denseBathConditionalArithmetic {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) (n : ℕ) (h : Fin n → Fin p) :
    Arithmetic (Vector ℝ p) :=
  if hn : n < k then
    countedNormalizedWeights (fun a ↦ torusPrefixArithmetic (denseBathCandidateRows A e hn h a) hr)
  else pure (Vector.ofFn fun _ ↦ (p : ℝ)⁻¹)

omit [NeZero p] in
theorem run_denseBathConditionalArithmetic {k n : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hD : D ≠ 0) {r : ℕ} (hr : 0 < r)
    (hn : n < k) (h : Fin n → Fin p) :
    (denseBathConditionalArithmetic A e hr n h).run =
      (Vector.ofFn (normalizedMass (denseBathOrderedWeight A e r n h)),
        Multiplicative.ofAdd (p * (torusEstimateCount L D p r
          (2 * torusActivityCount (2 * r + 3) D p + 1) + 2))) := by
  rw [denseBathConditionalArithmetic, dite_eq_left hn]
  exact run_countedNormalizedWeights _ _ _ fun a ↦ by
    rw [denseBathOrderedWeight, dite_eq_left hn]
    exact run_torusPrefixArithmetic (denseBathCandidateRows A e hn h a) hD hr

/-- The counted sampler uses one independent uniform variate per measured
site and the same estimated conditional weights as the mathematical law. -/
def countedDenseBathTranscript {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) {r : ℕ} (hr : 0 < r) (u : Fin k → unitInterval) :
    Arithmetic (Fin k → Fin p) :=
  countedCategoricalTranscript (denseBathConditionalArithmetic A e hr) k u

omit [Fact (2 < L)] in
theorem denseBathOrderedWeight_pos {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (r : ℕ) (hD : 0 < D)
    (hA : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) :
    ∀ (n : ℕ) (h : Fin n → Fin p) (a : Fin p), 0 < denseBathOrderedWeight A e r n h a := by
  intro n h a
  unfold denseBathOrderedWeight
  split
  · rename_i hn
    let B := denseBathCandidateRows A e hn h a
    have hB (U : Finset (TorusVertex L L)) : 0 < partialContraction B U := hA _ _ U
    have hp : 0 < p := NeZero.pos p
    have hScale : 0 < torusWeightScale L D p := by unfold torusWeightScale; positivity
    change 0 < torusPrefixEstimate B r
    unfold torusPrefixEstimate
    split
    · exact mul_pos hScale (Finset.prod_pos fun _ _ ↦ div_pos (hB _) (hB _))
    · exact mul_pos hScale (hB _)
  · exact zero_lt_one

/-- Every actual output event has the mass of the normalized prefix
transcript used in the statistical proof. -/
theorem countedDenseBathTranscript_law {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hD : 0 < D) {r : ℕ} (hr : 0 < r)
    (hA : ∀ H y U, 0 < partialContraction (bornDefectRows A H y) U) (h : Fin k → Fin p) :
    let Q := fun n g ↦ normalizedMass (denseBathOrderedWeight A e r n g)
    (Measure.pi fun _ : Fin k ↦ (volume : Measure unitInterval))
      {u | (countedDenseBathTranscript A e hr u).run.1 = h} =
          ENNReal.ofReal (transcript Q k h) := by
  intro Q
  have hK (n : ℕ) (hn : n < k) (g : Fin n → Fin p) :
      (denseBathConditionalArithmetic A e hr n g).run.1 = Vector.ofFn (Q n g) :=
    congrArg Prod.fst (run_denseBathConditionalArithmetic A e hD.ne' hr hn g)
  have hSet : {u | (countedDenseBathTranscript A e hr u).run.1 = h} =
      {u | categoricalTranscript Q k u = h} := by
    ext u
    change ((countedCategoricalTranscript (denseBathConditionalArithmetic A e hr) k u).run.1 = h) ↔ _
    rw [countedCategoricalTranscript_value _ Q k hK k le_rfl]
    rfl
  rw [hSet, categoricalTranscript_law Q
    (fun n g a ↦ (SequentialSampling.normalizedMass_pos _ (denseBathOrderedWeight_pos A e r hD hA n g) a).le)
    (fun n g ↦ SequentialSampling.sum_normalizedMass _ (denseBathOrderedWeight_pos A e r hD hA n g))]

/-- The arithmetic bound holds for every input and every realized draw. -/
theorem countedDenseBathTranscript_cost {k : ℕ} (A : SquareTorusRows L D p)
    (e : Fin k ↪ TorusVertex L L) (hD : 2 ≤ D) {r : ℕ} (hr : 0 < r)
    (u : Fin k → unitInterval) :
    (countedDenseBathTranscript A e hr u).run.2.toAdd ≤
      k * p * ((6 * p + 27) * (L * L) * D ^ (32 * r + 32) + 4) := by
  let c := torusEstimateCount L D p r (2 * torusActivityCount (2 * r + 3) D p + 1)
  have hD₀ : D ≠ 0 := by omega
  have hK (n : ℕ) (hn : n < k) (h : Fin n → Fin p) :
      (denseBathConditionalArithmetic A e hr n h).run.2.toAdd ≤ p * (c + 2) := by
    rw [run_denseBathConditionalArithmetic A e hD₀ hr hn h]
    rfl
  have hCount := countedCategoricalTranscript_cost (denseBathConditionalArithmetic A e hr) k
    (p * (c + 2)) hK k le_rfl u
  refine hCount.trans ?_
  have hc := torusEstimateCount_le (p := p) (NeZero.pos L) hD r
  calc
    _ = k * p * (c + 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _)

/-- The explicit polynomial bound at the radius used in the dense sampler. -/
def denseBathSamplingPolynomial (L D p m : ℕ) (C β ε η : ℝ) : ℝ :=
  let N := L * L
  let a := 64 * Real.log D / β
  (m : ℝ) * p * ((6 * p + 27) * N * ((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
    (((m * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) ^ a + 4)

/-- True-history candidate log errors bound the measured TV error of the
actual counted sampler, with a common logarithmic radius and uniform cost. -/
theorem countedDenseBathSampler_of_logErrors {m : ℕ}
    (e : Fin m ↪ TorusVertex L L) (hD : 2 ≤ D) (hp : 1 < p)
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε < 1)
    (hη : 0 < η) (hη₁ : η < 1) :
    let G := torusGraph L L
    let μ := gaussianGraphLaw G D p
    let N := L * L
    let θ := Real.exp (-β)
    let r := sharpSparseSamplingRadius L p m C θ ε η
    let P (z : gaussianGraphSamples G D p) := sharpOrderedHistoryMass (gaussianGraphRows z) e
    let Run (A : SquareTorusRows L D p) (u : Fin m → unitInterval) :=
      (countedDenseBathTranscript (r := r) A e (prefixRadius_pos _ _ _ _ _) u).run
    let Q (z : gaussianGraphSamples G D p) (h : Fin m → Fin p) :=
      ((Measure.pi fun _ : Fin m ↦ (volume : Measure unitInterval))
        {u | (Run (gaussianGraphRows z) u).1 = h}).toReal
    (∀ (i : Fin m) (g : Fin i.val → Fin p) (b : Fin p),
      let E (z : gaussianGraphSamples G D p) :=
        let A := gaussianGraphRows z
        sharpOrderedHistoryMass A (sharpOrderedPrefix e i.isLt.le) g *
          |Real.log (denseBathOrderedWeight A e r i g b) -
            Real.log (torusWeightScale L D p * sharpOrderedWeight A e i g b)|
      Integrable E μ ∧ (∫ z, E z ∂μ) ≤ ((N : ℝ) ^ 2 * C * Real.exp (-β * (r + 1 : ℕ))) / (p : ℝ) ^ i.val) →
    μ.real {z | ε < SequentialSampling.finiteTV (P z) (Q z)} ≤ η ∧
    ∀ A u, ((Run A u).2.toAdd : ℝ) ≤ denseBathSamplingPolynomial L D p m C β ε η := by
  intro G μ N θ r P Run Q hMoment
  let a := 64 * Real.log D / β
  have hDpos : 0 < D := by omega
  have hp₀ : p ≠ 0 := NeZero.ne p
  have hpPos : 0 < p := zero_lt_one.trans hp
  have hScale : 0 < torusWeightScale L D p := by unfold torusWeightScale; positivity
  have hθ : 0 < θ := Real.exp_pos _
  have hθ₁ : θ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)
  let Z (z : gaussianGraphSamples G D p) :=
    transcript (fun n g ↦ normalizedMass (denseBathOrderedWeight (gaussianGraphRows z) e r n g)) m
  have hAll : ∀ᵐ z ∂μ, ∀ H y U, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H y) U := by
    apply ae_all_iff.mpr
    intro H
    exact ae_all_iff.mpr fun y ↦ gaussianGraph_bornDefect_ae_pos hDpos.ne' hp₀ H y
  have hR : 0 < r := prefixRadius_pos _ _ _ _ _
  have hWeight : ∀ᵐ z ∂μ, ∀ (n : ℕ) (g : Fin n → Fin p) (b : Fin p),
      0 < denseBathOrderedWeight (gaussianGraphRows z) e r n g b := by
    filter_upwards [hAll] with z hz
    exact denseBathOrderedWeight_pos (gaussianGraphRows z) e r hDpos hz
  have hLaw : Q =ᵐ[μ] Z := by
    filter_upwards [hAll] with z hz
    funext h
    have hRun := countedDenseBathTranscript_law (gaussianGraphRows z) e hDpos hR hz h
    have hZ : 0 ≤ Z z h :=
      SequentialSampling.transcript_nonneg _ (fun n g b ↦
        (SequentialSampling.normalizedMass_pos _
          (denseBathOrderedWeight_pos (gaussianGraphRows z) e r hDpos hz n g) b).le) m h
    exact (congrArg ENNReal.toReal hRun).trans (ENNReal.toReal_ofReal hZ)
  have hExp : Real.exp (-β * (((r + 1 : ℕ) : ℝ))) = θ ^ (r + 1) := by
    rw [mul_comm, Real.exp_nat_mul]
  have hBudget := sharpSparseSamplingRadius_budget L p m hC hθ hθ₁ hε hη
  have hErrBudget : 2 * (m : ℝ) * (p : ℝ) *
      ((N : ℝ) ^ 2 * C * Real.exp (-β * (r + 1 : ℕ))) ≤ ε * η := by
    rw [hExp, mul_assoc ((N : ℝ) ^ 2)]
    exact hBudget
  have hBad := sharpOrderedSampling_bad_measure_le_of_logErrors e hDpos.ne' hp₀
    (fun A ↦ denseBathOrderedWeight A e r) (torusWeightScale L D p) hScale hε hErrBudget hWeight hMoment
  refine ⟨?_, ?_⟩
  · apply le_trans _ hBad
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hLaw] with z hz
    change (ε < SequentialSampling.finiteTV (P z) (Q z)) →
      (ε < SequentialSampling.finiteTV (P z) (Z z))
    rw [hz]
    exact fun h ↦ h
  · intro A₀ u
    unfold denseBathSamplingPolynomial
    have hCost := countedDenseBathTranscript_cost A₀ e hD hR u
    by_cases hm : m = 0
    · have hZero := Nat.eq_zero_of_le_zero (by simpa only [hm, zero_mul] using hCost)
      change ((countedDenseBathTranscript A₀ e hR u).run.2.toAdd : ℝ) ≤ _
      rw [hZero, Nat.cast_zero, hm, Nat.cast_zero, zero_mul, zero_mul]
    have hm₀ : 0 < m := Nat.pos_of_ne_zero hm
    have hN : 0 < N := Nat.mul_pos (NeZero.pos L) (NeZero.pos L)
    have hQueries : 0 < m * p * N ^ 2 := Nat.mul_pos (Nat.mul_pos hm₀ hpPos) (pow_pos hN _)
    have hD₁ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hRad : r = prefixRadius (m * p * N ^ 2) C β ε η := by
      simp only [r, θ, sharpSparseSamplingRadius, Real.log_exp, neg_neg, N]
    have hPow := prefix_radius_power_le hQueries hC hβ hε hε₁.le hη hη₁.le hD₁ 32 32
    have hB : (D : ℝ) ^ (32 * r + 32) ≤ ((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
        (((m * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) ^ a := by
      rw [hRad]
      norm_num [a] at hPow ⊢
      exact hPow
    change ((countedDenseBathTranscript A₀ e hR u).run.2.toAdd : ℝ) ≤ _
    calc
      _ ≤ (m : ℝ) * p * ((6 * p + 27) * N * (D : ℝ) ^ (32 * r + 32) + 4) := by exact_mod_cast hCost
      _ ≤ (m : ℝ) * p * ((6 * p + 27) * N * (((D : ℝ) ^ (64 : ℕ) * prefixRadiusFactor C β ^ a) *
          (((m * p * N ^ 2 : ℕ) : ℝ) / (ε * η)) ^ a) + 4) := by gcongr
      _ = _ := by ring

end PEPSProofs.ReadoutBorn
