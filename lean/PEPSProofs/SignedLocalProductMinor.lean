import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Deterministic score obstruction for the random minors in
`thm:signedlocalproducts`. Rows and columns may repeat. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Equiv
open scoped Nat

variable {q : ℕ}

/-- If the determinant vanishes, every nonzero term has a distinct
competitor within a factor of q factorial in modulus. -/
theorem exists_competing_term (A : Matrix (Fin q) (Fin q) ℂ) (hA : A.det = 0)
    (π : Perm (Fin q)) (hp : 0 < ∏ i, ‖A i (π i)‖) :
    ∃ σ : Perm (Fin q), σ ≠ π ∧ (∏ i, ‖A i (π i)‖) ≤ (q ! : ℝ) * ∏ i, ‖A i (σ i)‖ := by
  classical
  let t (σ : Perm (Fin q)) := ((Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i)
  have ht (σ : Perm (Fin q)) : ‖t σ‖ = ∏ i, ‖A i (σ i)‖ := by
    unfold t
    rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
  let others := (univ : Finset (Perm (Fin q))).erase π
  have hsum : ∑ σ ∈ others, t σ = -t π := by
    have hz : ∑ σ, t σ = 0 := by
      simpa only [Matrix.det_apply', Matrix.transpose_apply, t] using (Matrix.det_transpose A).trans hA
    exact eq_neg_of_add_eq_zero_left ((sum_erase_add _ t (mem_univ π)).trans hz)
  have hbound : (∏ i, ‖A i (π i)‖) ≤ ∑ σ ∈ others, ‖t σ‖ := by
    simpa only [hsum, norm_neg, ht π] using norm_sum_le others t
  have hne : others.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hbound
    exact hp.not_ge hbound
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image others (fun τ ↦ ‖t τ‖) hne
  have hcard : others.card ≤ q ! := by
    simpa only [Fintype.card_perm, Fintype.card_fin] using card_le_univ others
  refine ⟨σ,(mem_erase.mp hσ).1,hbound.trans ?_⟩
  calc
    _ ≤ ∑ _τ ∈ others, ‖t σ‖ := sum_le_sum hmax
    _ = (others.card : ℝ) * ‖t σ‖ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (q ! : ℝ) * ∏ i, ‖A i (σ i)‖ := by
      rw [ht]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- The factor C is common to every entry, and cancels from the
score difference even when it depends on all the conditioned tensors. -/
theorem exists_close_scores (A : Matrix (Fin q) (Fin q) ℂ) (hA : A.det = 0)
    (X : Fin q → Fin q → ℝ) {a b C h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) (hh : 0 < h)
    (hEntry : ∀ i j, a * C * Real.exp (h * X i j) ≤ ‖A i j‖ ∧
      ‖A i j‖ ≤ b * C * Real.exp (h * X i j)) :
    ∃ π σ : Perm (Fin q), π ≠ σ ∧
      |(∑ i, X i (π i)) - ∑ i, X i (σ i)| ≤
        h⁻¹ * (Real.log (q ! : ℝ) + q * Real.log (b / a)) := by
  classical
  let S (τ : Perm (Fin q)) := ∑ i, X i (τ i)
  let M (τ : Perm (Fin q)) := ∏ i, ‖A i (τ i)‖
  have hp (i j) : 0 < ‖A i j‖ :=
    lt_of_lt_of_le (by positivity) (hEntry i j).1
  have hm (τ) : 0 < M τ := prod_pos fun i _ ↦ hp i (τ i)
  have hLog (τ) : Real.log (M τ) = ∑ i, Real.log ‖A i (τ i)‖ :=
    Real.log_prod fun i _ ↦ (hp _ _).ne'
  have hSum (τ) (d : ℝ) (hd : 0 < d) :
      (∑ i, Real.log (d * C * Real.exp (h * X i (τ i)))) =
        q * (Real.log d + Real.log C) + h * S τ := by
    simp only [Real.log_mul (mul_pos hd hC).ne' (Real.exp_pos _).ne', Real.log_mul hd.ne' hC.ne',
      Real.log_exp, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, S, mul_sum, mul_add]
  obtain ⟨π,_,hπ⟩ := exists_max_image univ S univ_nonempty
  obtain ⟨σ,hσ,hle⟩ := exists_competing_term A hA π (hm π)
  have hf : 0 < (q ! : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hgap : q * (Real.log a + Real.log C) + h * S π ≤
      Real.log (q ! : ℝ) + (q * (Real.log b + Real.log C) + h * S σ) := by
    calc
      _ ≤ Real.log (M π) := by
        rw [← hSum π a ha, hLog]
        exact sum_le_sum fun i _ ↦ Real.log_le_log (by positivity) (hEntry i (π i)).1
      _ ≤ Real.log ((q ! : ℝ) * M σ) := Real.log_le_log (hm π) hle
      _ ≤ _ := by
        rw [Real.log_mul hf.ne' (hm σ).ne', ← hSum σ b hb, hLog]
        exact add_le_add_right (sum_le_sum fun i _ ↦ Real.log_le_log (hp i (σ i)) (hEntry i (σ i)).2) _
  refine ⟨π,σ,Ne.symm hσ,?_⟩
  change |S π - S σ| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (hπ σ (mem_univ σ))), Real.log_div hb.ne' ha.ne',
    le_inv_mul_iff₀ hh]
  linarith

/-- Turn the relative accuracy event into the two entry bounds used
in the determinant argument, keeping the two unit log-error factors. -/
theorem accurate_entry_bounds {z : ℂ} {ε C x e : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hC : 0 < C) (he : |e| ≤ 1)
    (hz : ‖z / ((C * Real.exp (x + e) : ℝ) : ℂ) - 1‖ < ε) :
    (1 - ε) * Real.exp (-1) * C * Real.exp x ≤ ‖z‖ ∧
    ‖z‖ ≤ (1 + ε) * Real.exp 1 * C * Real.exp x := by
  let v := C * Real.exp (x + e)
  have hv : 0 < v := mul_pos hC (Real.exp_pos _)
  have h := (abs_norm_sub_norm_le (z / (v : ℂ)) 1).trans hz.le
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv, norm_one] at h
  have hl : (1 - ε) * v ≤ ‖z‖ := (le_div_iff₀ hv).mp (by linarith [(abs_le.mp h).1])
  have hu : ‖z‖ ≤ (1 + ε) * v := (div_le_iff₀ hv).mp (by linarith [(abs_le.mp h).2])
  constructor
  · refine le_trans ?_ hl
    rw [show v = C * (Real.exp x * Real.exp e) by rw [← Real.exp_add]]
    calc
      _ = (1 - ε) * (C * (Real.exp x * Real.exp (-1))) := by ring
      _ ≤ _ := by gcongr; exact (abs_le.mp he).1
  · refine hu.trans ?_
    rw [show v = C * (Real.exp x * Real.exp e) by rw [← Real.exp_add]]
    calc
      _ ≤ (1 + ε) * (C * (Real.exp x * Real.exp 1)) := by gcongr; exact (abs_le.mp he).2
      _ = _ := by ring

end PEPSProofs.SignedLocalProduct
