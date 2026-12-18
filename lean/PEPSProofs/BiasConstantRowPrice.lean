import PEPSProofs.BiasConstantContourRate

/-! The area, perimeter and seam terms in the Markov row estimate.
The two directions will be combined by the geometric mean. -/

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Perimeter of the closed neighborhood is bounded by b + 8 + 4n/L.
The last two terms yield the factor J^(2+n/L), where J = 41/36. -/
theorem row_log_bound (n b β : ℕ) (d t : ℝ) (hβ : β ≤ b)
    (hd : d ≤ b + 8 + 4 * t) :
    Real.log (rowWeight n b (b - β)) ≤
      (2 + t) * Real.log (41 / 36) +
        (n * Real.log (2 / 5) + β * Real.log (3 / 5) +
          ((4 * (n : ℝ) - b) * Real.log (21 / 16) + (2 * b) * Real.log (19 / 24) +
            (4 * (β : ℝ) - b - d) * Real.log (41 / 36)) / 4) := by
  have ha : Real.log (21 / 40) = Real.log (2 / 5) + Real.log (21 / 16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hj : Real.log (41 / 60) = Real.log (3 / 5) + Real.log (41 / 36) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [log_rowWeight, Nat.cast_sub hβ, ha, hj]
  have hp := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 41 / 36)
  linarith only [mul_le_mul_of_nonneg_right hd hp]

end PEPSProofs.BiasConstant
