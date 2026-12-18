import PEPSProofs.BiasConstantFractional

/-! Shape factors for the last paragraph of `bias:prop:partialsix`.
The constants refer to the actual support size (both holes included)
and the edge boundary, counted with multiplicity. -/

noncomputable section

namespace PEPSProofs.BiasConstant

def secondBase : ℝ := 25 * 1.056 / (4 * 1152)

def shapeX : ℝ := secondBase ^ (3 / 11 : ℝ) * (1.368 : ℝ) ^ (8 / 11 : ℝ)

def shapeY : ℝ := (5 : ℝ) ^ (-3 / 22 : ℝ)

def shapeWeight (n b : ℕ) : ℝ := shapeX ^ n * shapeY ^ b

def activityBound (D : ℝ) (n b : ℕ) : ℝ :=
  Real.sqrt (4 * D * secondBase ^ n * (5 : ℝ) ^ (-((b : ℝ) / 2)))

theorem shapeWeight_nonneg (n b : ℕ) : 0 ≤ shapeWeight n b := by
  unfold shapeWeight shapeX shapeY secondBase
  positivity

private theorem activityBound_rpow {D : ℝ} (hD : 0 < D) (n b : ℕ) :
    activityBound D n b ^ (6 / 11 : ℝ) =
      (4 * D) ^ (3 / 11 : ℝ) * (secondBase ^ (3 / 11 : ℝ)) ^ n * shapeY ^ b := by
  have hb : 0 < secondBase := by unfold secondBase; norm_num
  rw [activityBound, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (6 / 11) = 3 / 11 by norm_num,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hb.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
    shapeY, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5),
    mul_comm (n : ℝ) (3 / 11), show -((b : ℝ) / 2) * (3 / 11) = (-3 / 22) * b by ring]

/-- Keep exactly the perimeter discount, while allowing an extra deletion
factor so both site weights have the same exponent. -/
theorem componentCost_le_shape {D : ℝ} (hD : 0 < D) (m b : ℕ) :
    componentCost m (activityBound D (m + 2) b) ≤
      (4 * D) ^ (3 / 11 : ℝ) * shapeWeight (m + 2) b := by
  have hb : 0 < secondBase := by unfold secondBase; norm_num
  have hy : 0 < shapeY := by unfold shapeY; positivity
  have hc : (2 : ℝ) ^ (-(6 / 11) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hd : (1.368 : ℝ) ^ ((8 / 11 : ℝ) * ↑(m + 1)) ≤
      ((1.368 : ℝ) ^ (8 / 11 : ℝ)) ^ (m + 2) := by
    rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1.368)]
    exact pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) (by norm_num)) (by omega)
  rw [componentCost, activityBound_rpow hD, shapeWeight, shapeX, mul_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hd
    (by positivity) (by positivity)).trans_eq ?_
  ring

end PEPSProofs.BiasConstant
