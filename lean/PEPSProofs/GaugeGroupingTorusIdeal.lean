import PEPSProofs.GaugeGroupingPairedWeights
import PEPSProofs.GaugeGroupingIdealSampling

/-! Apply the ideal-proposal bounds to the actual paired torus weights. -/

open TNLean.PEPS
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {L p D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] {Labels : Type*}

private theorem torusPairedWeight_absSum_pos (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) (hs : 0 < torusRealGroupedSign x block G) :
    0 < ∑ j, |torusPairedWeight x block G j| := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun h ↦ ?_
  rw [torusRealGroupedSign_eq_paired, ← h, div_zero] at hs
  exact (lt_irrefl _ hs).elim

/-- The two finite-sample bounds for the minimum-variance proposal of the
actual gauge-transformed torus records. -/
theorem torusPairedIdeal_success_bounds {M : ℕ} (hM : 0 < M) (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D) (proposal : PMF (TorusPairedRecord (D := D) block))
    (hproposal : ∀ j, (proposal j).toReal = |torusPairedWeight x block G j| /
      (∑ k, |torusPairedWeight x block G k|))
    (hs₀ : 0 < torusRealGroupedSign x block G) (hs₁ : torusRealGroupedSign x block G ≤ 1 / 2)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let s := torusRealGroupedSign x block G
    let probability := idealProposalSuccessProbability M (torusPairedWeight x block G) proposal ε
    ((1 + ε) * M * s < 1 → probability = 0) ∧
      (∀ δ : ℝ, 0 < δ → δ < 2 → (M : ℝ) ≤ s ^ (-2 + δ) →
        probability ≤ 3 * Real.sqrt s + 2 * s ^ (δ / 2)) :=
  idealProposal_success_bounds hM _ proposal (torusPairedWeight_absSum_pos x block G hs₀)
    hproposal (torusRealGroupedSign_eq_paired x block G) hs₀ hs₁ hε₀ hε₁

/-- On the uniform sign event, ideal sampling has exponential relative-error
suppression for the sample counts in the manuscript. -/
theorem torusPairedIdeal_success_le_exp {M B : ℕ} (hM : 0 < M) (x : TorusGaugeSample L p D)
    (block : TorusVertex L L → Labels) (G : TorusGauge L D)
    (hB : BlockComponentsBounded (torusGraph L L) block B)
    (proposal : PMF (TorusPairedRecord (D := D) block))
    (hproposal : ∀ j, (proposal j).toReal = |torusPairedWeight x block G j| /
      (∑ k, |torusPairedWeight x block G k|))
    (hs₀ : 0 < torusRealGroupedSign x block G) {ε δ b : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 2) (hb : Real.log 2 ≤ b)
    (hx : x ∉ torusLargeSignEvent Labels B (Real.exp (-b)))
    (hsize : (M : ℝ) ≤ Real.exp ((2 - δ) * b)) :
    idealProposalSuccessProbability M (torusPairedWeight x block G) proposal ε ≤
      3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2)) := by
  have hs : torusRealGroupedSign x block G ≤ Real.exp (-b) :=
    le_of_not_gt fun hbad ↦ hx ⟨block, G, hB, hbad⟩
  have hs₁ : torusRealGroupedSign x block G ≤ 1 / 2 := calc
    _ ≤ Real.exp (-b) := hs
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hb)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  exact idealProposal_success_le_exp hM _ proposal (torusPairedWeight_absSum_pos x block G hs₀)
    hproposal (torusRealGroupedSign_eq_paired x block G) hs₀ hs₁ hε₀ hε₁ hδ₀ hδ₁ hs hsize

end PEPSProofs.GaugeGrouping
