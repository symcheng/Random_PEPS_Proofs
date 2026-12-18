import PEPSProofs.ReadoutDeletionEightDimerCertificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order

/-! Soundness of the rational upward square-root rounding in the
dimer certificate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

/-- The rational integer-square-root calculation bounds the exact
square root of every nonnegative rational input. -/
theorem sqrt_le_sqrtUpper {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (sqrtUpper x : ℝ) := by
  let s : ℕ := 10 ^ (30 : ℕ)
  let m := Nat.sqrt (x.num.toNat * s ^ 2 / x.den) + 1
  have hs : 0 < s := by unfold s; positivity
  have hNat : x.num.toNat * s ^ 2 < m ^ 2 * x.den :=
    (Nat.div_lt_iff_lt_mul x.den_pos).mp (Nat.lt_succ_sqrt' _)
  have hRat : (x.num.toNat : ℚ) * (s : ℚ) ^ 2 < (m : ℚ) ^ 2 * x.den := by exact_mod_cast hNat
  have hNum : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have hSq : x < ((m : ℚ) / s) ^ 2 := by
    rw [← Rat.num_div_den x, ← hNum, div_pow]
    exact (div_lt_div_iff₀ (by exact_mod_cast x.den_pos) (by positivity)).mpr hRat
  have hBound : (0 : ℝ) ≤ ((m : ℝ) / s) := by positivity
  have hCast : (sqrtUpper x : ℝ) = (m : ℝ) / s := by
    change (((m : ℚ) / s : ℚ) : ℝ) = _
    simp only [Rat.cast_div, Rat.cast_natCast]
  rw [hCast, Real.sqrt_le_left hBound]
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hSq.le

end PEPSProofs.ReadoutBorn.EightDimerCertificate
