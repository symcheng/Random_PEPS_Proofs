import PEPSProofs.ReadoutSamplingArithmetic
import PEPSProofs.ReadoutSamplingRadius
import PEPSProofs.SequentialBinarySampler

/-! The ball sampler run on the original Gaussian network. Accuracy and
arithmetic cost refer to the same sampler and the same radius. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (countedThresholdTranscript run_countedThresholdTranscript thresholdTranscript
  thresholdTranscript_law transcript finiteTV transcript_nonneg)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Evaluate only the conditional requested at each step of the transcript. -/
def countedReadoutSample {k : ℕ} (A : SquareTorusRows L D 2) (q : ℝ)
    (e : Fin k ↪ TorusVertex L L) (R : ℕ) (u : Fin k → unitInterval) : Arithmetic (Fin k → Fin 2) :=
  countedThresholdTranscript (orderedReadoutArithmetic A q e R) k u

theorem run_countedReadoutSample {k : ℕ} (A : SquareTorusRows L D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin k ↪ TorusVertex L L) (R : ℕ)
    (u : Fin k → unitInterval) :
    (countedReadoutSample A q e R u).run =
      (thresholdTranscript (fun n h ↦ orderedReadoutKernel A q e (fun i ↦ torusPrefixBall (e i) R) n h 0) k u,
        Multiplicative.ofAdd (k * (readoutConditionalCount L D R + 1))) :=
  run_countedThresholdTranscript _ _ k _ (fun n hn h ↦ run_orderedReadoutArithmetic A hq hq₁ hD e R n hn h)
    k le_rfl u

/-- The actual conditional output mass, with fresh independent randomness
at each step and the tensor input held fixed. -/
def countedReadoutMass {k : ℕ} (A : SquareTorusRows L D 2) (q : ℝ) (e : Fin k ↪ TorusVertex L L)
    (R : ℕ) (s : Fin k → Fin 2) : ℝ :=
  (Measure.pi (fun _ : Fin k ↦ (volume : Measure unitInterval))).real
    {u | (countedReadoutSample A q e R u).run.1 = s}

theorem countedReadoutMass_eq_transcript {k : ℕ} (A : SquareTorusRows L D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (e : Fin k ↪ TorusVertex L L)
    (R : ℕ) (s : Fin k → Fin 2) :
    countedReadoutMass A q e R s = transcript (orderedReadoutKernel A q e (fun i ↦ torusPrefixBall (e i) R)) k s := by
  let B := fun i ↦ torusPrefixBall (e i) R
  let P := orderedReadoutKernel A q e B
  have hp := orderedReadoutKernel_nonneg A hq hq₁ e B
  have hs := sum_orderedReadoutKernel A q e B
  simp only [countedReadoutMass, measureReal_def, run_countedReadoutSample A hq hq₁ hD e R]
  change ((Measure.pi (fun _ : Fin k ↦ (volume : Measure unitInterval)))
    {u | thresholdTranscript (fun n h ↦ P n h 0) k u = s}).toReal = transcript P k s
  rw [thresholdTranscript_law P hp hs, ENNReal.toReal_ofReal (transcript_nonneg P hp k s)]

/-- A uniform true-history decay bound implies polynomial cost per complete
sample and the stated total-variation accuracy under the original law. -/
theorem countedReadoutSampler_of_decay {k : ℕ} {q ε η C β : ℝ}
    (hk : 0 < k) (hD : 2 ≤ D) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (e : Fin k ↪ TorusVertex L L)
    (hdecay : ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
      torusStepError D q H v R ≤ C * (1 - 2 * q) * Real.exp (-β * R)) :
    let R := prefixRadius k C (2 * β) ε η
    let a := 2 * 16 * Real.log D / (2 * β)
    let G := torusGraph L L
    (∀ A : SquareTorusRows L D 2, ∀ u : Fin k → unitInterval,
      ((countedReadoutSample A q e R u).run.2.toAdd : ℝ) ≤
        (37 * (D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor C (2 * β) ^ a) *
          (k : ℝ) * ((k : ℝ) / (ε * η)) ^ a) ∧
    (gaussianGraphLaw G D 2).real {x |
      ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e) (countedReadoutMass (gaussianGraphRows x) q e R)} ≤ η := by
  intro R a G
  have hq₂ : q ≤ 1 := by linarith
  have hD₀ : D ≠ 0 := by omega
  constructor
  · intro A u
    rw [run_countedReadoutSample A hq.le hq₂ hD₀ e R]
    exact orderedReadoutCount_polynomial (L := L) hk hD hC hβ hε hε₁ hη hη₁
  · have hMass (A : SquareTorusRows L D 2) : countedReadoutMass A q e R =
        transcript (orderedReadoutKernel A q e (fun i ↦ torusPrefixBall (e i) R)) k :=
      funext (countedReadoutMass_eq_transcript A hq.le hq₂ hD₀ e R)
    simp_rw [hMass]
    exact orderedReadout_bad_measure_le_at_log_radius hk hq hq₁ hD₀ hε hη hC hβ e hdecay

/-- The available finite-D readout bound supplies the accuracy and cost
of the same counted sampler when `D ≥ 16` and `q ≥ 1/16`. -/
theorem sixteen_countedReadoutSampler {q : ℝ} (hD : 16 ≤ D) (hq : 1 / 16 ≤ q) (hq₁ : q ≤ 1 / 2) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (k : ℕ) (_hk : 0 < k) (e : Fin k ↪ TorusVertex L L) {ε η : ℝ},
        0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
        let R := prefixRadius k C (2 * β) ε η
        let a := 2 * 16 * Real.log D / (2 * β)
        let G := torusGraph L L
        (∀ A : SquareTorusRows L D 2, ∀ u : Fin k → unitInterval,
          ((countedReadoutSample A q e R u).run.2.toAdd : ℝ) ≤
            (37 * (D : ℝ) ^ (48 : ℕ) * prefixRadiusFactor C (2 * β) ^ a) *
              (k : ℝ) * ((k : ℝ) / (ε * η)) ^ a) ∧
        (gaussianGraphLaw G D 2).real {x |
          ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e)
            (countedReadoutMass (gaussianGraphRows x) q e R)} ≤ η := by
  let ρ : ℝ := 999 / 1000
  obtain ⟨C, hC, hStep⟩ := sixteen_torusStepError_uniform D hD hq hq₁ (ρ := ρ)
    (by norm_num [ρ]) (by norm_num [ρ])
  let β := -Real.log ρ
  have hρ₀ : 0 < ρ := by norm_num [ρ]
  have hρ₁ : ρ < 1 := by norm_num [ρ]
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hρ₀ hρ₁)
  refine ⟨C, β, hC, hβ, fun k hk e ε η hε hε₁ hη hη₁ ↦ ?_⟩
  apply countedReadoutSampler_of_decay hk (by omega) (by linarith) hq₁ hC hβ hε hε₁ hη hη₁ e
  intro H v R hv
  simpa only [β, neg_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hρ₀]
    using hStep L H v R hv

end PEPSProofs.ReadoutBorn
