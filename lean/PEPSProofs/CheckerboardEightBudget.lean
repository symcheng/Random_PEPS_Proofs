import PEPSProofs.CheckerboardEightRows
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The scaled quartic is a lower bound for the exponential of the spin budget. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

def cost (c : Fin 2) (d : ℕ) : ℝ := ((spin c d : ℝ) + 10) / scale

def premium : ℝ := 233606 / (scale : ℝ)

def base (c : Fin 2) (d : ℕ) : ℝ := Real.exp (2 * cost c d)

def extra : ℝ := Real.exp (2 * premium)

def tariff (c : Fin 2) (d i : ℕ) : ℝ :=
  base c d * extra ^ (if i = 1 then 1 else 0 : ℕ)

theorem lower (x : ℕ) :
    (poly x : ℝ) / (24 * (scale : ℝ) ^ 4) ≤ Real.exp (x / (scale : ℝ)) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (by positivity) 5)
  simp only [poly, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem shift_le (c : Fin 2) (d i : ℕ) :
    ((shift c d i).toNat : ℝ) / scale ≤
      2 * cost c d + (if i = 1 then 2 * premium else 0) + Real.log (rank c) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (shift_nonneg c d i)]
  push_cast [shift]
  have hlog := Real.log_two_gt_d9
  fin_cases c <;> by_cases h : i = 1 <;>
    norm_num [h, cost, rank, premium, scale, shift] <;> linarith

theorem rank_pos (c : Fin 2) : 0 < rank c := by
  unfold rank
  omega

theorem poly_le (c : Fin 2) (d i : ℕ) :
    (poly (shift c d i).toNat : ℝ) / (24 * (scale : ℝ) ^ 4 * rank c) ≤ tariff c d i := by
  have hr : 0 < (rank c : ℝ) := by exact_mod_cast rank_pos c
  rw [← div_div, div_le_iff₀ hr]
  refine (lower _).trans ((Real.exp_le_exp.mpr (shift_le c d i)).trans_eq ?_)
  rw [Real.exp_add, Real.exp_log hr, Real.exp_add]
  by_cases h : i = 1 <;> simp [tariff, base, extra, h]

theorem root_base (d : ℕ) : 1 ≤ base 0 d := by
  apply Real.one_le_exp_iff.mpr
  simp only [cost, spin, ↓reduceIte]
  split_ifs <;> norm_num [scale]

end PEPSProofs.ReadoutBorn.CheckerboardEight
