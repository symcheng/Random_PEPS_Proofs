import PEPSProofs.CheckerboardSevenGiftDimerColumns

/-! The order-eight angular Taylor remainder at inverse power eight-thirds
is bounded by four-fifths of the explicit inverse-cube remainder. -/

open Finset MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ)

private theorem sharpCubeRoot_le {x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) :
    x ^ (1 / 3 : ℝ) ≤ 13 / 10 := by
  by_contra! h
  have h3 := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 13 / 10) (by decide : 3 ≠ 0)
  have hPow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [hPow] at h3
  norm_num at h3
  linarith

private def sharpInverseTaylorEight (s : ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 8, (inverseTaylorCoeff s j : ℝ) * (1 - x) ^ j

private theorem inverse_eightThird_le_taylor_eight_low {x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) :
    x ^ (-(8 / 3 : ℝ)) ≤ sharpInverseTaylorEight (8 / 3) x +
      (4 / 5 : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)) := by
  refine inverse_eightThird_le_taylor_eight_on hx (by norm_num) h2 ?_
  have hRoot := sharpCubeRoot_le (x := 2) (by norm_num) le_rfl
  exact (mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 1621477 / 2657205)).trans (by norm_num)

private theorem inverse_eightThird_le_taylor_eight_high {x : ℝ} (hx : 0 < x) (h₂ : 2 ≤ x) :
    x ^ (-(8 / 3 : ℝ)) ≤ sharpInverseTaylorEight (8 / 3) x +
      (4 / 5 : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)) := by
  have hPow : x ^ (-(8 / 3 : ℝ)) ≤ ((x ^ (2 : ℕ))⁻¹ : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine hPow.trans ((mul_le_mul_iff_of_pos_left (by positivity : 0 < x ^ (3 : ℕ))).mp ?_)
  have hLeft : x ^ (3 : ℕ) * ((x ^ (2 : ℕ))⁻¹ : ℝ) = x := by
    field_simp [hx.ne']
  have hRight : x ^ (3 : ℕ) * (sharpInverseTaylorEight (8 / 3) x +
      (4 / 5 : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹))) =
      x ^ 3 * sharpInverseTaylorEight (8 / 3) x +
        (4 / 5 : ℝ) * (1 - x) ^ 8 * (1 + 8 * x + 36 * x ^ 2) := by
    field_simp [hx.ne']
  rw [hLeft, hRight]
  apply sub_nonneg.mp
  -- Translation by two gives a polynomial with nonnegative coefficients.
  have hCoeffs :
      x ^ 3 * sharpInverseTaylorEight (8 / 3) x +
        (4 / 5 : ℝ) * (1 - x) ^ 8 * (1 + 8 * x + 36 * x ^ 2) - x =
      (2760182 / 98415 : ℝ) + (5035417 / 19683) * (x - 2) +
        (6709642 / 6561) * (x - 2) ^ 2 + (47194693 / 19683) * (x - 2) ^ 3 +
        (72026728 / 19683) * (x - 2) ^ 4 + (41498276 / 10935) * (x - 2) ^ 5 +
        (53252108 / 19683) * (x - 2) ^ 6 + (25737638 / 19683) * (x - 2) ^ 7 +
        (2686676 / 6561) * (x - 2) ^ 8 + (1474748 / 19683) * (x - 2) ^ 9 +
        (597832 / 98415) * (x - 2) ^ 10 := by
    norm_num [sharpInverseTaylorEight, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
    ring
  rw [hCoeffs]
  have : 0 ≤ x - 2 := sub_nonneg.mpr h₂
  positivity

/-- The Taylor remainder at inverse order eight-thirds is below
four-fifths of the explicit inverse-cube remainder on the positive axis. -/
theorem inverse_eightThird_le_taylor_eight_sharp {x : ℝ} (hx : 0 < x) :
    x ^ (-(8 / 3 : ℝ)) ≤ sharpInverseTaylorEight (8 / 3) x +
      (4 / 5 : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)) := by
  by_cases h₂ : x ≤ 2
  · exact inverse_eightThird_le_taylor_eight_low hx h₂
  · exact inverse_eightThird_le_taylor_eight_high hx (le_of_not_ge h₂)

/-- The four-fifths comparison, combined with any exact degree-sixteen
table, supplies a native single-donation bound. -/
theorem singleGiftDimerColumnNative_inverse_endpoint_sharp_of_table {b : ℕ}
    (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j)
    {p : ℚ} (hp : 0 ≤ p)
    (hNumeric : radialMajorantQ 686 * radialMajorantQ (7 * b) *
      singleGiftDimerAngularUpperWith (4 / 5) raw ^ 3 ≤ p ^ 3) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b,
      ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂(singleGiftDimerColumnNativeLaw b)) ≤ ENNReal.ofReal (p : ℝ) := by
  refine singleGiftDimerColumnNative_inverse_endpoint_of_taylor hb raw hRaw (by norm_num) hp ?_ hNumeric
  intro x hx _
  simpa only [Rat.cast_div, Rat.cast_ofNat, sharpInverseTaylorEight] using inverse_eightThird_le_taylor_eight_sharp hx

#print axioms singleGiftDimerColumnNative_inverse_endpoint_sharp_of_table

#print axioms inverse_eightThird_le_taylor_eight_sharp

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
