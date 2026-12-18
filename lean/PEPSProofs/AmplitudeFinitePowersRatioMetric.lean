import PEPSProofs.AmplitudeFinitePowersInverseRatio

/-! A bounded distance for comparing multiplicative insertion ratios. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

/-- Relative discrepancy on positive reals. In particular, common factors cancel. -/
def discrepancy (a b : ℝ) := |a - b| / (a + b)

variable {a b c d u w t : ℝ}

theorem discrepancy_range (ha : 0 < a) (hb : 0 < b) :
    0 ≤ discrepancy a b ∧ discrepancy a b ≤ 1 := by
  unfold discrepancy
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem discrepancy_symm (a b : ℝ) : discrepancy a b = discrepancy b a := by
  unfold discrepancy
  rw [abs_sub_comm, add_comm]

theorem discrepancy_ordered (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    discrepancy a c ≤ discrepancy a b + discrepancy b c := by
  have hc := ha.trans_le hac
  unfold discrepancy
  rw [abs_of_nonpos (sub_nonpos.mpr hac)]
  rcases le_total b a with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (h.trans hac))]
    field_simp
    nlinarith
  rcases le_total c b with g | g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr g)]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g))
    (sub_nonneg.mpr hac)]

theorem discrepancy_triangle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    discrepancy a c ≤ discrepancy a b + discrepancy b c := by
  rcases le_total a c with h | h
  · exact discrepancy_ordered ha hb h
  rw [discrepancy_symm a c, discrepancy_symm a b, discrepancy_symm b c, add_comm]
  exact discrepancy_ordered hc hb h

theorem discrepancy_cross (hb : 0 < b) (hd : 0 < d) :
    discrepancy (a / b) (c / d) = discrepancy (a * d) (b * c) := by
  unfold discrepancy
  rw [div_sub_div _ _ hb.ne' hd.ne', div_add_div _ _ hb.ne' hd.ne', abs_div,
    abs_of_pos (mul_pos hb hd), div_div_div_cancel_right₀ (mul_pos hb hd).ne']

theorem bad_denominator (ha : 0 < a) (hu : 0 < u) (ht : 0 < t) (h : a ≤ t ^ 2 * u) :
    1 ≤ t * Real.sqrt (u / a) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [one_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, one_le_div ha]
  exact h

theorem discrepancy_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 < u) (hw : 0 < w) (ht : 0 < t) :
    discrepancy (a / b) (c / d) ≤ |(a * d - b * c) / (u * w)| / t ^ 4 +
      t * (Real.sqrt (u / a) + Real.sqrt (w / d)) := by
  rw [discrepancy_cross hb hd]
  have hh := (discrepancy_range (mul_pos ha hd) (mul_pos hb hc)).2
  rcases le_total a (t ^ 2 * u) with h | h
  · rw [mul_add]
    exact hh.trans (le_add_of_nonneg_of_le (by positivity)
      (le_add_of_le_of_nonneg (bad_denominator ha hu ht h) (by positivity)))
  rcases le_total d (t ^ 2 * w) with g | g
  · rw [mul_add]
    exact hh.trans (le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_of_le (by positivity) (bad_denominator hd hw ht g)))
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [discrepancy, abs_div, abs_of_pos (mul_pos hu hw), div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  convert mul_le_mul h g (by positivity) ha.le using 1
  ring

end PEPSProofs.AmplitudeFinitePowers
