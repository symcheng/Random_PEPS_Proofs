import PEPSProofs.BiasConstantRadius
import PEPSProofs.BiasConstantReduction
import PEPSProofs.BiasConstantMeanInverse

/-! Counted algorithm for `bias:thm:constant` on raw entries. The remaining
inputs are the two estimates in `UniformSupportBounds`. -/

open MeasureTheory
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Use 1 on exceptional inputs where the computed number is nonpositive. -/
def positiveOutput (z : ℝ) : ℝ := if 0 < z then z else 1

/-- The only real inputs besides the site entries are the tolerances.
The integer C is a fixed uniform constant. -/
def algorithm (C : ℕ) (ε η : ℝ) (A : NativeTorusRows L 2 2) : Arithmetic ℝ := do
  let r ← scanRadius (L * L) C ε η L L
  let z ← countedEstimate (nativeRowsToSquare A) r
  WriterT.mk (positiveOutput z, Multiplicative.ofAdd 1)

def totalCount (L r : ℕ) : ℕ := scanCount L + (estimateCount L (min r L) + 1)

variable {ε η : ℝ} {C r : ℕ}

theorem run_algorithm (A : NativeTorusRows L 2 2) (hr : 0 < r)
    (ht : radiusTest (L * L) C r ε η)
    (hf : ∀ s, 0 < s → radiusTest (L * L) C s ε η → r ≤ s) :
    (algorithm C ε η A).run =
      (positiveOutput (estimate (normalized A) (32 ^ (L * L)) r),
        Multiplicative.ofAdd (totalCount L r)) := by
  rw [algorithm, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind,
    run_scanRadius hr ht hf, ← min_def]
  dsimp only
  rw [TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, run_countedEstimate,
    ← normalized_eq_productF, capped_estimate]
  rfl

theorem totalCount_le {m : ℕ} (hm : 0 < m) (r : ℕ) :
    totalCount m r ≤ 50 * (m * m) * 2 ^ (32 * r + 32) := by
  let P := 2 ^ (32 * r + 32)
  have h₁ : scanCount m + 1 ≤ 11 * (m * m) :=
    (Nat.add_le_add_right (scanCount_le m) 1).trans (by nlinarith)
  have h₂ := (estimateCount_le hm (min r m)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (min_le_left r m)) 32)))
  have h₃ : scanCount m + 1 ≤ 11 * (m * m) * P :=
    h₁.trans (Nat.le_mul_of_pos_right _ (by unfold P; positivity))
  unfold totalCount
  unfold P at h₃
  nlinarith only [h₂, h₃]

/-- Absolute degree, independent of the mean, noise level and uniform constant. -/
def degree : ℝ := 2 * (32 : ℕ) * Real.log 2 / rate

def prefactor (C : ℕ) : ℝ :=
  50 * ((2 : ℝ) ^ (32 + 32 : ℕ) * prefixRadiusFactor (500000 * C) rate ^ degree)

theorem polynomial_count {m : ℕ} (hm : 0 < m) (hC : 0 < C)
    (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) (hη' : η < 1)
    (hf : ∀ s, 0 < s → radiusTest (m * m) C s ε η → r ≤ s) :
    (totalCount m r : ℝ) ≤ prefactor C * (m * m : ℕ) *
      (((m * m : ℕ) : ℝ) / (ε * η)) ^ degree := by
  have h := first_radius_power_le (Nat.mul_pos hm hm) hC hε hε'.le hη hη'.le hf
    (by norm_num : (1 : ℝ) ≤ 2) 32 32
  calc
    _ ≤ 50 * ((m * m : ℕ) : ℝ) * (2 : ℝ) ^ (32 * r + 32) := by
      exact_mod_cast totalCount_le hm r
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (50 : ℝ) * (m * m : ℕ))).trans_eq ?_
      unfold prefactor degree
      ring

/-- Parameter-free evaluation, with a cost and positivity guarantee on
every input. The probability is for the native shifted Gaussian arrays. -/
def Guarantee (L C : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    (μ : ℂ) (σ ε η : ℝ) : Prop :=
  (∀ A : NativeTorusRows L 2 2,
    0 < (algorithm C ε η A).run.1 ∧
    ((algorithm C ε η A).run.2.toAdd : ℝ) ≤ prefactor C * (L * L : ℕ) *
      (((L * L : ℕ) : ℝ) / (ε * η)) ^ degree) ∧
  1 - η ≤ (nativeTorusLaw L 2 2).real {x |
    let A := sampleRows μ σ x
    |(algorithm C ε η A).run.1 - nativeTorusSquaredNorm A| ≤ ε * nativeTorusSquaredNorm A}

theorem guarantee_of_decay {μ : ℂ} {σ : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) (hη' : η < 1)
    (hd : LogDecay (nativeTorusLaw L 2 2) (fun x ↦ normalized (sampleRows μ σ x)) C) :
    Guarantee L C μ σ ε η := by
  obtain ⟨r, hr, ht, hf, _, hgood⟩ := logarithmic_radius_success
    (normalized_ae_pos μ hσ) (ae_of_all _ fun x ↦ normalized_empty (sampleRows μ σ x)) hd hC
    (by positivity : 0 < (32 : ℝ) ^ (L * L)) hε hε' hη hη'
  constructor
  · intro A
    rw [run_algorithm A hr ht hf]
    refine ⟨?_, polynomial_count (NeZero.pos L) hC hε hε' hη hη' hf⟩
    dsimp only [positiveOutput]
    split <;> first | assumption | norm_num
  · refine hgood.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro x hx
    change 0 < estimate (normalized (sampleRows μ σ x)) _ r ∧ _ at hx
    change |(algorithm C ε η (sampleRows μ σ x)).run.1 - nativeTorusSquaredNorm _| ≤ _
    rw [run_algorithm _ hr ht hf]
    dsimp only [positiveOutput]
    rw [ite_eq_left hx.1]
    simpa only [norm_univ] using hx.2

/-- Remaining bounds. The same C must work for every allowed side
length and every bias ratio at least six. -/
def UniformSupportBounds (C : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [Fact (1 < m)], 4 ≤ m →
    ∀ (μ : ℂ) (σ : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
      ∃ a : Finset (TorusVertex m m) → ℝ, ConnectedMoments μ σ a ∧ ContourSum a C

/-- Conditional form of `bias:thm:constant`. In particular no positivity
or cross-ratio assumption on the estimator is required here. -/
theorem fixed_bias_of_support_bounds (hC : 0 < C) (hb : UniformSupportBounds C)
    (hL : 4 ≤ L) (μ : ℂ) (σ : ℝ) (hσ : 0 < σ) (hκ : 6 ≤ ‖μ‖ / σ)
    (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) (hη' : η < 1) :
    Guarantee L C μ σ ε η := by
  have hμ : μ ≠ 0 := by
    intro h
    norm_num [h] at hκ
  obtain ⟨a, hm, hc⟩ := hb L hL μ σ hσ hκ
  exact guarantee_of_decay hσ hC hε hε' hη hη'
    (logDecay_of_moments hμ hσ (meanDeletionMoment hμ hσ) hm hc)

end PEPSProofs.BiasConstant
