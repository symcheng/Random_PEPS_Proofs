import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A comparison-based final step for the strip estimator in `thm:striplog`. -/

namespace PEPSProofs.Circuit

/-- Each successful comparison adds one fixed grid spacing. -/
noncomputable def stripGrid (N c : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (3 * N),
    if (2 : ℝ) ^ (2 * (j + 1) + c) ≤ x ^ 2 then Real.log 2 else 0

private theorem stripGrid_test (j c : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (2 * (j + 1) + c) ≤ x ^ 2 ↔
      ((j : ℝ) + 1) * Real.log 2 ≤ Real.log x - (c : ℝ) * Real.log 2 / 2 := by
  by_cases hx : x = 0
  · rw [hx, Real.log_zero, sq, zero_mul]
    have hp : 0 < ((j : ℝ) + 1) * Real.log 2 := by positivity
    have hc : 0 ≤ (c : ℝ) * Real.log 2 / 2 := by positivity
    exact iff_of_false (not_le.mpr (by positivity)) (by linarith)
  · rw [← Real.log_le_log_iff (by positivity) (sq_pos_of_ne_zero hx),
      Real.log_pow, Real.log_pow]
    push_cast
    constructor <;> intro h <;> linarith

/-- Either every threshold is met, or the next step exceeds the target. -/
private theorem stripGrid_bounds (m : ℕ) (z d : ℝ) (hd : 0 < d) :
    let s := ∑ j ∈ Finset.range m, if ((j : ℝ) + 1) * d ≤ z then d else 0
    s ≤ (m : ℝ) * d ∧ s ≤ max 0 z ∧ (s = (m : ℝ) * d ∨ z < s + d) := by
  let s (k : ℕ) := ∑ j ∈ Finset.range k, if ((j : ℝ) + 1) * d ≤ z then d else 0
  change s m ≤ (m : ℝ) * d ∧ s m ≤ max 0 z ∧ (s m = (m : ℝ) * d ∨ z < s m + d)
  induction m with
  | zero => simp [s]
  | succ m ih =>
    have hs : s (m + 1) = s m + (if ((m : ℝ) + 1) * d ≤ z then d else 0) :=
      Finset.sum_range_succ _ _
    rw [hs, Nat.cast_succ]
    obtain ⟨hu, hz, ha⟩ := ih
    split
    · rename_i h
      have hg := ha.resolve_right (by linarith)
      rw [hg, add_mul, one_mul]
      exact ⟨le_rfl, by linarith [le_max_right 0 z], Or.inl rfl⟩
    · rename_i h
      rw [add_zero]
      refine ⟨by linarith, hz, Or.inr ?_⟩
      rcases ha with h' | h' <;> linarith

/-- If the corrected logarithm estimates `y` to accuracy `e` and `y` lies
within `e` of the grid interval, discretization costs at most one more step. -/
theorem stripGrid_error (N c : ℕ) (x y e : ℝ)
    (he : |(Real.log x - (c : ℝ) * Real.log 2 / 2) - y| ≤ e) (hlo : -e ≤ y)
    (hhi : y ≤ 3 * (N : ℝ) * Real.log 2 + e) :
    |stripGrid N c x - y| ≤ e + Real.log 2 := by
  have hd : 0 < Real.log 2 := by positivity
  have h := stripGrid_bounds (3 * N) (Real.log x - (c : ℝ) * Real.log 2 / 2) _ hd
  dsimp only at h
  push_cast at h
  obtain ⟨-, hu, hl⟩ := h
  simp only [stripGrid, stripGrid_test]
  rw [abs_le] at he ⊢
  constructor
  · rcases hl with hl | hl <;> linarith
  · rcases le_max_iff.mp hu with hu | hu <;> linarith

end PEPSProofs.Circuit
