import PEPSProofs.SequentialSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Normalize positive finite weights and propagate errors in their logarithms
through the conditional laws of a sequential sampler. -/

open scoped BigOperators

namespace PEPSProofs.SequentialSampling

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Normalize the weights by their total mass. -/
noncomputable def normalizedMass (w : α → ℝ) (a : α) : ℝ :=
  w a / ∑ b, w b

private theorem weightSum_pos (w : α → ℝ) (hw : ∀ a, 0 < w a) : 0 < ∑ a, w a :=
  Finset.sum_pos (fun a _ ↦ hw a) Finset.univ_nonempty

theorem normalizedMass_pos (w : α → ℝ) (hw : ∀ a, 0 < w a) (a : α) :
    0 < normalizedMass w a :=
  div_pos (hw a) (weightSum_pos w hw)

theorem sum_normalizedMass (w : α → ℝ) (hw : ∀ a, 0 < w a) :
    ∑ a, normalizedMass w a = 1 := by
  simp only [normalizedMass, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (weightSum_pos w hw).ne'

omit [Nonempty α] in
private theorem finiteTV_eq_one_sub_overlap (P Q : α → ℝ)
    (hP : ∑ a, P a = 1) (hQ : ∑ a, Q a = 1) :
    finiteTV P Q = 1 - ∑ a, min (P a) (Q a) := by
  have h (a : α) : |P a - Q a| = P a + Q a - 2 * min (P a) (Q a) := by
    rcases le_total (P a) (Q a) with ha | ha
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), min_eq_left ha]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr ha), min_eq_right ha]
      ring
  simp only [finiteTV, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ]
  ring

/-- Uniform error `δ` in the logarithms of the unnormalized weights gives
total variation at most `2δ` between their normalized laws. -/
theorem finiteTV_normalizedMass_le_log_error (w w' : α → ℝ)
    (hw : ∀ a, 0 < w a) (hw' : ∀ a, 0 < w' a) (δ : ℝ)
    (hδ : ∀ a, |Real.log (w' a) - Real.log (w a)| ≤ δ) :
    finiteTV (normalizedMass w) (normalizedMass w') ≤ 2 * δ := by
  have hu : 0 ≤ δ := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact (abs_nonneg _).trans (hδ a)
  have hUpper (a : α) : w' a ≤ Real.exp δ * w a := by
    have h : Real.log (w' a) ≤ δ + Real.log (w a) := by
      linarith only [(abs_le.mp (hδ a)).2]
    simpa only [Real.exp_add, Real.exp_log (hw' a), Real.exp_log (hw a)] using Real.exp_le_exp.mpr h
  have hLower (a : α) : Real.exp (-δ) * w a ≤ w' a := by
    have h : -δ + Real.log (w a) ≤ Real.log (w' a) := by
      linarith only [(abs_le.mp (hδ a)).1]
    simpa only [Real.exp_add, Real.exp_log (hw' a), Real.exp_log (hw a)] using Real.exp_le_exp.mpr h
  have hTotal : (∑ a, w' a) ≤ Real.exp δ * ∑ a, w a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ ↦ hUpper a)
  have hScale : Real.exp (-(2 * δ)) = Real.exp (-δ) / Real.exp δ := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hDomination (a : α) : Real.exp (-(2 * δ)) * normalizedMass w a ≤ normalizedMass w' a := by
    unfold normalizedMass
    rw [hScale, div_mul_div_comm]
    calc
      _ ≤ w' a / (Real.exp δ * ∑ b, w b) :=
        div_le_div_of_nonneg_right (hLower a) (mul_pos (Real.exp_pos δ) (weightSum_pos w hw)).le
      _ ≤ _ := div_le_div_of_nonneg_left (hw' a).le (weightSum_pos w' hw') hTotal
  have hOverlap : Real.exp (-(2 * δ)) ≤ ∑ a, min (normalizedMass w a) (normalizedMass w' a) := by
    have he : Real.exp (-(2 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu])
    calc
      _ = Real.exp (-(2 * δ)) * ∑ a, normalizedMass w a := by rw [sum_normalizedMass w hw, mul_one]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun a _ ↦ le_min ?_ (hDomination a))
        exact mul_le_of_le_one_left (normalizedMass_pos w hw a).le he
  rw [finiteTV_eq_one_sub_overlap _ _ (sum_normalizedMass w hw) (sum_normalizedMass w' hw')]
  exact (sub_le_sub_left hOverlap 1).trans (by linarith only [Real.add_one_le_exp (-(2 * δ))])

/-- A sum of absolute log errors is a convenient bound when an expected
maximum is unavailable. -/
theorem finiteTV_normalizedMass_le_sum_log_error (w w' : α → ℝ)
    (hw : ∀ a, 0 < w a) (hw' : ∀ a, 0 < w' a) :
    finiteTV (normalizedMass w) (normalizedMass w') ≤
      2 * ∑ a, |Real.log (w' a) - Real.log (w a)| :=
  finiteTV_normalizedMass_le_log_error w w' hw hw' _ fun a ↦
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (Real.log (w' b) - Real.log (w b))) (Finset.mem_univ a)

/-- The full transcript error is bounded by the one-step log errors averaged
over the exact histories. This holds for any finite outcome alphabet. -/
theorem finiteTV_normalizedMass_transcript_le
    (w w' : ∀ n : ℕ, (Fin n → α) → α → ℝ)
    (hw : ∀ n h a, 0 < w n h a) (hw' : ∀ n h a, 0 < w' n h a) (k : ℕ) :
    let P := fun n h ↦ normalizedMass (w n h)
    let Q := fun n h ↦ normalizedMass (w' n h)
    finiteTV (transcript P k) (transcript Q k) ≤
      ∑ n ∈ Finset.range k, ∑ h, transcript P n h * (2 * ∑ a, |Real.log (w' n h a) - Real.log (w n h a)|) := by
  intro P Q
  have hP (n : ℕ) (h : Fin n → α) (a : α) : 0 ≤ P n h a :=
    (normalizedMass_pos _ (hw n h) a).le
  have hQ (n : ℕ) (h : Fin n → α) (a : α) : 0 ≤ Q n h a :=
    (normalizedMass_pos _ (hw' n h) a).le
  refine (finiteTV_transcript_le P Q hP hQ (fun n h ↦ sum_normalizedMass _ (hw' n h)) k).trans ?_
  exact Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (finiteTV_normalizedMass_le_sum_log_error _ _ (hw n h) (hw' n h))
      (transcript_nonneg P hP n h)

end PEPSProofs.SequentialSampling
