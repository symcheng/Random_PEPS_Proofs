import PEPSProofs.CheckerboardSevenGiftDimerSharpTaylor

/-! A polynomial certificate for the order-eight remainder. The
narrow dimer uses an inverse-cube correction and a constant correction
with separate coefficients. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff)

/-- The degree-seven Taylor polynomial at one for the inverse
eight-thirds power. -/
def narrowSevenRowInverseTaylor (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - x) ^ j

private def narrowEnvelopePositive (z : ℝ) : ℝ :=
  (5 / 2 : ℝ) +
  (19 : ℝ) * z +
  (82 : ℝ) * z ^ 2 +
  (545 : ℝ) * z ^ 4 +
  (930 : ℝ) * z ^ 5 +
  (1168 : ℝ) * z ^ 6 +
  (824 : ℝ) * z ^ 7 +
  (6341110 / 19683 : ℝ) * z ^ 13 +
  (16852066 / 729 : ℝ) * z ^ 14 +
  (355379612 / 6561 : ℝ) * z ^ 15 +
  (1093009301 / 13122 : ℝ) * z ^ 16 +
  (24078644 / 243 : ℝ) * z ^ 17 +
  (1880121776 / 19683 : ℝ) * z ^ 18 +
  (1492963132 / 19683 : ℝ) * z ^ 19 +
  (108435584 / 2187 : ℝ) * z ^ 20 +
  (519989368 / 19683 : ℝ) * z ^ 21 +
  (220002296 / 19683 : ℝ) * z ^ 22 +
  (3600 : ℝ) * z ^ 23 +
  (800 : ℝ) * z ^ 24 +
  (100 : ℝ) * z ^ 25

private def narrowEnvelopeNegative (z : ℝ) : ℝ :=
  (1329 / 2 : ℝ) * z ^ 8 +
  (73075508 / 19683 : ℝ) * z ^ 9 +
  (157876624 / 19683 : ℝ) * z ^ 10 +
  (25418048 / 2187 : ℝ) * z ^ 11 +
  (206530549 / 19683 : ℝ) * z ^ 12

private def narrowEnvelopePolynomial (z : ℝ) : ℝ :=
  narrowEnvelopePositive z + 244 * z ^ 3 - narrowEnvelopeNegative z

private theorem narrowEnvelopePolynomial_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ narrowEnvelopePolynomial z := by
  by_cases h : z ≤ 1 / 2
  · have hNeg : narrowEnvelopeNegative z ≤ 244 * z ^ 3 := by
      unfold narrowEnvelopeNegative
      calc
        _ = z ^ 3 * ((1329 / 2 : ℝ) * z ^ 5 +
            (73075508 / 19683 : ℝ) * z ^ 6 +
            (157876624 / 19683 : ℝ) * z ^ 7 +
            (25418048 / 2187 : ℝ) * z ^ 8 +
            (206530549 / 19683 : ℝ) * z ^ 9) := by ring
        _ ≤ z ^ 3 * ((1329 / 2 : ℝ) * (1 / 2 : ℝ) ^ 5 +
            (73075508 / 19683 : ℝ) * (1 / 2 : ℝ) ^ 6 +
            (157876624 / 19683 : ℝ) * (1 / 2 : ℝ) ^ 7 +
            (25418048 / 2187 : ℝ) * (1 / 2 : ℝ) ^ 8 +
            (206530549 / 19683 : ℝ) * (1 / 2 : ℝ) ^ 9) := by gcongr
        _ ≤ z ^ 3 * 244 := mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg hz _)
        _ = 244 * z ^ 3 := by ring
    exact sub_nonneg.mpr (hNeg.trans (le_add_of_nonneg_left (by unfold narrowEnvelopePositive; positivity)))
  · have hz' : 0 ≤ z - 1 / 2 := sub_nonneg.mpr (le_of_not_ge h)
    have hEq : narrowEnvelopePolynomial z =
      (21563462941019 / 165112971264 : ℝ) +
      (67603515552067 / 82556485632 : ℝ) * (z - 1 / 2) +
      (2301267440897 / 1146617856 : ℝ) * (z - 1 / 2) ^ 2 +
      (35880672979273 / 5159780352 : ℝ) * (z - 1 / 2) ^ 3 +
      (380644874877847 / 5159780352 : ℝ) * (z - 1 / 2) ^ 4 +
      (50572403330429 / 95551488 : ℝ) * (z - 1 / 2) ^ 5 +
      (527189543365339 / 214990848 : ℝ) * (z - 1 / 2) ^ 6 +
      (884267175307115 / 107495424 : ℝ) * (z - 1 / 2) ^ 7 +
      (56760616899247 / 2654208 : ℝ) * (z - 1 / 2) ^ 8 +
      (4818723789653639 / 107495424 : ℝ) * (z - 1 / 2) ^ 9 +
      (521721681741227 / 6718464 : ℝ) * (z - 1 / 2) ^ 10 +
      (14053147374865 / 124416 : ℝ) * (z - 1 / 2) ^ 11 +
      (468246243108803 / 3359232 : ℝ) * (z - 1 / 2) ^ 12 +
      (246728922319003 / 1679616 : ℝ) * (z - 1 / 2) ^ 13 +
      (6189653814055 / 46656 : ℝ) * (z - 1 / 2) ^ 14 +
      (21578587218959 / 209952 : ℝ) * (z - 1 / 2) ^ 15 +
      (57277653837719 / 839808 : ℝ) * (z - 1 / 2) ^ 16 +
      (1801432792871 / 46656 : ℝ) * (z - 1 / 2) ^ 17 +
      (2915742486805 / 157464 : ℝ) * (z - 1 / 2) ^ 18 +
      (585919110293 / 78732 : ℝ) * (z - 1 / 2) ^ 19 +
      (21579057359 / 8748 : ℝ) * (z - 1 / 2) ^ 20 +
      (25923720223 / 39366 : ℝ) * (z - 1 / 2) ^ 21 +
      (2687266346 / 19683 : ℝ) * (z - 1 / 2) ^ 22 +
      (20700 : ℝ) * (z - 1 / 2) ^ 23 +
      (2050 : ℝ) * (z - 1 / 2) ^ 24 +
      (100 : ℝ) * (z - 1 / 2) ^ 25 := by
      unfold narrowEnvelopePolynomial narrowEnvelopePositive narrowEnvelopeNegative
      ring
    rw [hEq]
    positivity

private theorem narrowEnvelope_identity (z : ℝ) :
    (z ^ 3) ^ 3 * narrowSevenRowInverseTaylor (z ^ 3) +
      (1 - z ^ 3) ^ 8 * ((5 / 2 : ℝ) + 100 * (z ^ 3) ^ 3) - z =
        (z - 1) ^ 8 * narrowEnvelopePolynomial z := by
  unfold narrowEnvelopePolynomial narrowEnvelopePositive narrowEnvelopeNegative
  norm_num [narrowSevenRowInverseTaylor, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  ring

/-- On the entire positive axis, the remainder is controlled by one
inverse cube and one constant. -/
theorem inverse_eightThird_le_taylor_eight_narrow {x : ℝ} (hx : 0 < x) :
    x ^ (-(8 / 3 : ℝ)) ≤ narrowSevenRowInverseTaylor x +
      (1 - x) ^ 8 * ((5 / 2 : ℝ) * (x ^ 3)⁻¹ + 100) := by
  let z := x ^ (1 / 3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  have hCube : z ^ (3 : ℕ) = x := by
    unfold z
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hPower : x ^ (-(8 / 3 : ℝ)) = z / x ^ (3 : ℕ) := by
    unfold z
    rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  apply (mul_le_mul_iff_of_pos_left (pow_pos hx (3 : ℕ))).mp
  rw [hPower, mul_div_cancel₀ _ (pow_ne_zero _ hx.ne')]
  have hRight : x ^ 3 * (narrowSevenRowInverseTaylor x +
        (1 - x) ^ 8 * ((5 / 2 : ℝ) * (x ^ 3)⁻¹ + 100)) =
      x ^ 3 * narrowSevenRowInverseTaylor x + (1 - x) ^ 8 * ((5 / 2 : ℝ) + 100 * x ^ 3) := by
    field_simp [hx.ne']
  rw [hRight, ← hCube]
  apply sub_nonneg.mp
  rw [narrowEnvelope_identity]
  exact mul_nonneg (by positivity) (narrowEnvelopePolynomial_nonneg hz.le)

#print axioms inverse_eightThird_le_taylor_eight_narrow

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
