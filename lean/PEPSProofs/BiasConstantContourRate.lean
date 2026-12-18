import PEPSProofs.BiasConstantLogCertificate
import PEPSProofs.BiasConstantShape

/-! The three counts in `bias:eq:contourcriterion`, normalized so their
weighted geometric mean times 0.99^n dominates the support cost. -/

noncomputable section

namespace PEPSProofs.BiasConstant

def areaWeight (n : ℕ) : ℝ := (4.526 : ℝ)⁻¹ ^ n

def turnWeight (n b k : ℕ) : ℝ :=
  (1.05 : ℝ)⁻¹ ^ n * (0.47 : ℝ) ^ b * (5 / 8 : ℝ) ^ (2 * k)

/-- The geometric mean of the two Markov directions before charging
the root and seam. The last factor combines the two k corrections. -/
def rowWeight (n b k : ℕ) : ℝ :=
  (21 / 40 : ℝ) ^ n * (3 / 5 : ℝ) ^ b * (21 / 16 : ℝ) ^ (-((b : ℝ) / 4)) *
    (19 / 24 : ℝ) ^ ((b : ℝ) / 2) * (41 / 36 : ℝ) ^ ((b : ℝ) / 2) *
    (41 / 60 : ℝ)⁻¹ ^ k

theorem log_rowWeight (n b k : ℕ) :
    Real.log (rowWeight n b k) = n * Real.log (21 / 40) + b * Real.log (3 / 5) -
      b / 4 * Real.log (21 / 16) + b / 2 * Real.log (19 / 24) +
        b / 2 * Real.log (41 / 36) - k * Real.log (41 / 60) := by
  simp (disch := positivity) only [rowWeight, Real.log_mul, Real.log_rpow, Real.log_pow,
    Real.log_inv]
  ring

theorem contour_rate (n b k : ℕ) (hk : 4 * k ≤ 3 * b) :
    shapeWeight n b ≤ (0.99 : ℝ) ^ n *
      (areaWeight n ^ (0.671 : ℝ) * turnWeight n b k ^ (0.095 : ℝ) *
        rowWeight n b k ^ (0.234 : ℝ)) := by
  have hs : 0 < shapeWeight n b := by unfold shapeWeight shapeX shapeY secondBase; positivity
  have ha : 0 < areaWeight n := by unfold areaWeight; positivity
  have ht : 0 < turnWeight n b k := by unfold turnWeight; positivity
  have hr : 0 < rowWeight n b k := by unfold rowWeight; positivity
  have h := log_boundary_rate b k (by positivity) (by positivity) (by exact_mod_cast hk)
  have h' := mul_le_mul_of_nonneg_left log_area_rate (Nat.cast_nonneg (α := ℝ) n)
  apply (Real.log_le_log_iff hs (by positivity)).mp
  simp (disch := positivity) only [shapeWeight, shapeX, shapeY, secondBase, Real.log_mul,
    Real.log_rpow, Real.log_pow, log_rowWeight, areaWeight, turnWeight, Real.log_inv,
    Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h, h']

end PEPSProofs.BiasConstant
