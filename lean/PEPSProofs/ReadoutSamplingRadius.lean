import PEPSProofs.ReadoutSamplingProbability
import PEPSProofs.ReadoutDeletionFiniteRows
import PEPSProofs.FixedObservableRadius

/-! A logarithmic radius for noisy readout, obtained from a uniform
true-history step bound. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SequentialSampling (transcript finiteTV)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

theorem orderedReadout_bad_measure_le_at_log_radius {k D : ℕ} {q ε η C β : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hq₁ : q ≤ 1 / 2) (hD : D ≠ 0)
    (hε : 0 < ε) (hη : 0 < η) (hC : 0 < C) (hβ : 0 < β)
    (e : Fin k ↪ TorusVertex L L)
    (hdecay : ∀ (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ), v ∉ H →
      torusStepError D q H v R ≤ C * (1 - 2 * q) * Real.exp (-β * R)) :
    let R := prefixRadius k C (2 * β) ε η
    let G := torusGraph L L
    (gaussianGraphLaw G D 2).real {x |
      ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e)
        (transcript (orderedReadoutKernel (gaussianGraphRows x) q e (fun i ↦ torusPrefixBall (e i) R)) k)} ≤ η := by
  intro R G
  apply orderedReadout_bad_measure_le hq hq₁ hD hε e
  have hεlog : Real.log (1 + ε) ≤ ε := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)
    linarith
  have hBudget := fixedSupportRadius_budget hk hC hβ hε hη
  calc
    _ ≤ ∑ _i : Fin k, C * Real.exp (-β * R) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hdecay _ _ _ (orderedPrefix_fresh e i)).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le (by linarith)) (Real.exp_nonneg _))
    _ = (k : ℝ) * C * Real.exp (-β * R) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ η * Real.log (1 + ε) := hBudget
    _ ≤ ε * η := by rw [mul_comm ε η]; gcongr

/-- The original-law accuracy claim for the already verified finite row
`D ≥ 16`, `1/16 ≤ q ≤ 1/2`, with a radius constant independent of the order. -/
theorem sixteen_orderedReadout_at_log_radius (D : ℕ) (hD : 16 ≤ D) {q : ℝ}
    (hq : 1 / 16 ≤ q) (hq₁ : q ≤ 1 / 2) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (k : ℕ) (_hk : 0 < k) (e : Fin k ↪ TorusVertex L L) {ε η : ℝ}, 0 < ε → 0 < η →
        let R := prefixRadius k C (2 * β) ε η
        let G := torusGraph L L
        (gaussianGraphLaw G D 2).real {x |
          ε < finiteTV (orderedHistoryProbability (gaussianGraphRows x) q e)
            (transcript (orderedReadoutKernel (gaussianGraphRows x) q e (fun i ↦ torusPrefixBall (e i) R)) k)} ≤ η := by
  let ρ : ℝ := 999 / 1000
  have hρ₀ : 0 < ρ := by norm_num [ρ]
  have hρ₁ : ρ < 1 := by norm_num [ρ]
  obtain ⟨C, hC, hStep⟩ := sixteen_torusStepError_uniform D hD hq hq₁ (ρ := ρ) (by norm_num [ρ]) hρ₁
  let β := -Real.log ρ
  have hβ : 0 < β := neg_pos.mpr (Real.log_neg hρ₀ hρ₁)
  refine ⟨C, β, hC, hβ, fun k hk e ε η hε hη ↦ ?_⟩
  apply orderedReadout_bad_measure_le_at_log_radius hk (by linarith) hq₁ (by omega) hε hη hC hβ e
  intro H v R hv
  simpa only [β, neg_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hρ₀]
    using hStep L H v R hv

end PEPSProofs.ReadoutBorn
