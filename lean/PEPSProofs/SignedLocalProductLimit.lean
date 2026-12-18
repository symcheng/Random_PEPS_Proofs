import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! The growing-minor limit in `thm:signedlocalproducts`. The conditional
accuracy estimates may vary with the conditioned data at every size. -/

namespace PEPSProofs.SignedLocalProduct

open Filter Asymptotics
open scoped Topology Nat

/-- A fixed positive success probability would force log t to be at most
a constant times q squared. The constant is independent of t and q. -/
theorem log_tubes_le_of_success {q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    {s C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hs : δ ≤ s)
    (hBound : s ^ (q ^ 2) ≤ C * (q ! : ℝ) ^ 2 * (1 + q * Real.log q) / Real.sqrt t) :
    Real.log t ≤ 2 * (4 + |Real.log C| + |Real.log δ|) * (q : ℝ) ^ 2 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hq₀ : (0 : ℝ) < q := by linarith
  have ht₀ : (0 : ℝ) < t := by linarith
  have hq₂ : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq'
  have hf : (0 : ℝ) < q ! := by exact_mod_cast Nat.factorial_pos q
  have hx : 0 < 1 + (q : ℝ) * Real.log q :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq₀.le (Real.log_natCast_nonneg q))
  have hs' := Real.log_le_log (pow_pos hδ (q ^ 2))
    ((pow_le_pow_left₀ hδ.le hs (q ^ 2)).trans hBound)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt ht₀.le,
    Real.log_mul (by positivity) hx.ne', Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hs'
  push_cast at hs'
  have hqlog : (q : ℝ) * Real.log q ≤ (q : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hq₀.le) hq₀.le
  have hfact : Real.log (q ! : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hle : (q ! : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
    exact (Real.log_le_log hf hle).trans ((Real.log_pow _ _).trans_le hqlog)
  have hconst : Real.log C ≤ |Real.log C| * (q : ℝ) ^ 2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hq₂)
  have hdelta := mul_le_mul_of_nonneg_right (neg_le_abs (Real.log δ)) (sq_nonneg (q : ℝ))
  linarith only [hs', hq₂, hqlog, hfact, hconst, hdelta, Real.log_le_self hx.le]

/-- The cutoff in n works for every conditional success probability
simultaneously, including data-dependent tables and growing minor sizes. -/
theorem eventually_lt_of_minor_bound (q t : ℕ → ℕ) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n) (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (hsmall : (fun n ↦ (q n : ℝ) ^ 2) =o[atTop] (fun n ↦ Real.log (t n))) :
    ∀ᶠ n in atTop, ∀ s : ℝ, s ^ (q n ^ 2) ≤
      C * ((q n)! : ℝ) ^ 2 * (1 + (q n : ℝ) * Real.log (q n)) / Real.sqrt (t n) → s < δ := by
  let A := 2 * (4 + |Real.log C| + |Real.log δ|)
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [hq, ht, hsmall.def (show 0 < (A + 1)⁻¹ by positivity)] with n hn htn ho
  intro s hbn
  by_contra! hbad
  have hlog : Real.log (t n) ≤ A * (q n : ℝ) ^ 2 :=
    log_tubes_le_of_success hn htn hC hδ hbad hbn
  change ‖(q n : ℝ) ^ 2‖ ≤ _ * ‖Real.log (t n)‖ at ho
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _), le_inv_mul_iff₀ (by positivity : 0 < A + 1)] at ho
  have hpos : 0 < (q n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn : (0 : ℝ) < q n) _
  linarith only [hlog, ho, hpos]

end PEPSProofs.SignedLocalProduct
