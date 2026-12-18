import PEPSProofs.SignedLocalProductScarcity

/-! Convert the 5n independent site bounds to the single absolute
constant in the proof of `thm:signedlocalproducts`. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

/-- Use the smaller interior tolerance also at both endpoints. This
only changes the absolute constant in the probability bound. -/
def tubeRadius (d : ℝ) (r t : ℕ) : ℝ :=
  d / (((2 * (r : ℝ) + 6) + 1) * ((t : ℝ) + 1))

theorem tubeRadius_pos {d : ℝ} (hd : 0 < d) (r t : ℕ) : 0 < tubeRadius d r t := by
  unfold tubeRadius
  positivity

theorem tubeRadius_le {d : ℝ} (hd' : d ≤ 1) (r t : ℕ) :
    tubeRadius d r t ≤ 1 / 7 := by
  unfold tubeRadius
  apply div_le_div₀ zero_le_one hd' (by norm_num : (0 : ℝ) < 7)
  nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t,
    show (0 : ℝ) ≤ (r : ℝ) * t by positivity]

/-- One absolute C suffices before t is chosen as a function of C.
The factor 320 counts 64 real coordinates at each of 5n sites. -/
theorem exists_tubeProbability_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r t : ℕ, tubeProbability C r t ≤
      ((c * tubeRadius d r t) ^ 64) ^ (5 * (2 * r + 6)) := by
  let b := Real.log (c * d)
  refine ⟨320 * (1 + 2 * |b|), by linarith [abs_nonneg b], ?_⟩
  intro r t
  let n := 2 * (r : ℝ) + 6
  let u := (n + 1) * ((t : ℝ) + 1)
  have hn : 6 ≤ n := by unfold n; simp
  have hu : 2 ≤ u := by
    exact le_trans (by linarith : 2 ≤ n + 1)
      (le_mul_of_one_le_right (by linarith) (by simp))
  have hl : 1 / 2 ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    exact (by norm_num : (1 : ℝ) / 2 ≤ 1 - 2⁻¹).trans
      (h.trans (Real.log_le_log (by norm_num) hu))
  have hδ : 0 < tubeRadius d r t := tubeRadius_pos hd _ _
  unfold tubeProbability
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.log_pow, tubeRadius,
    ← mul_div_assoc, Real.log_div (by positivity) (by positivity)]
  push_cast
  change -(320 * (1 + 2 * |b|) * n) * Real.log u ≤ 5 * n * (64 * (b - Real.log u))
  have hb : -2 * |b| * Real.log u ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg b), neg_abs_le b]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ n by linarith)]

end

end PEPSProofs.SignedLocalProduct
