import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBounds

/-! A sixth-degree majorant for the two traced 14-row dimer angles.
The inverse-sixth term is estimated separately by the fixed-density beta bound. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

theorem inverse_tangent {x : ℝ} (hx : 0 < x) :
    x ^ (-(8 / 3 : ℝ)) ≤ (x + 2) / (3 * x ^ 3) := by
  by_contra! h
  have hc := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
  rw [← Real.rpow_natCast (x ^ (-(8 / 3 : ℝ))) 3, ← Real.rpow_mul hx.le,
    show -(8 / 3 : ℝ) * ↑(3 : ℕ) = -↑(8 : ℕ) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_natCast] at hc
  field_simp at hc
  nlinarith only [hc, mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 8 by linarith)]

theorem cubic_residual {x : ℝ} (hx : 0 < x) :
    (1 - x) ^ 4 * ((2 + 9*x + 24*x^2) / (3*x^3)) ≤
      16 * (1 - x)^4 + 2250 * (1 - x)^6 + (x^6)⁻¹ / 4000 := by
  rcases le_total x 1 with h | h
  · have hq : 0 ≤ 17/3 + 40/3*x - 16*x^2 := by nlinarith
    have hp : (1-x) * (2/3 + 3*x + 8*x^2 - 16*x^3) ≤ 3/2 := by
      nlinarith only [mul_nonneg (sq_nonneg (x - 1/3)) hq, h]
    have ht := mul_le_mul_of_nonneg_right hp (pow_nonneg (sub_nonneg.mpr h) 3)
    have hw := sq_nonneg (3000 * (1 - x)^3 - (x^3)⁻¹)
    have ht' := div_le_div_of_nonneg_right ht (pow_nonneg hx.le 3)
    field_simp at hw ht' ⊢
    nlinarith only [hw, mul_le_mul_of_nonneg_right ht' (pow_nonneg hx.le 3)]
  · have hu : (2 + 9*x + 24*x^2) / (3*x^3) ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x-1), pow_nonneg (sub_nonneg.mpr h) 3]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1-x)^4)).trans
      (by
        rw [mul_comm _ (16 : ℝ)]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))

/-- Coefficients of 1 + 8d/3 + 5d² + 8d³ + 16d⁴ + 2250d⁶, with d = 1 - x. -/
def coeff : ℕ → ℚ
  | 0 => 6848 / 3
  | 1 => -40802 / 3
  | 2 => 33875
  | 3 => -45072
  | 4 => 33766
  | 5 => -13500
  | 6 => 2250
  | _ => 0

theorem envelope {x : ℝ} (hx : 0 < x) :
    x ^ (-(8 / 3 : ℝ)) ≤ (∑ j ∈ Finset.range 7, (coeff j : ℝ) * x ^ j) + (x^6)⁻¹ / 4000 := by
  refine (inverse_tangent hx).trans ?_
  have hid : (x + 2) / (3 * x ^ 3) =
      1 + 8/3*(1-x) + 5*(1-x)^2 + 8*(1-x)^3 +
        (1-x)^4 * ((2 + 9*x + 24*x^2) / (3*x^3)) := by
    field_simp
    ring
  rw [hid]
  refine (add_le_add le_rfl (cubic_residual hx)).trans_eq ?_
  norm_num [Finset.sum_range_succ, coeff]
  ring

def upper (raw : ℕ → ℚ) : ℚ :=
  ((List.range 7).map fun j ↦ coeff j * raw j).sum + 6 / 4000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem polynomial_mean (hm : Measurable X) (hp : ∀ᵐ z ∂μ, 0 < X z) (raw : ℕ → ℚ)
    (hr : ∀ j ≤ 6, (∫⁻ z, ENNReal.ofReal (X z ^ j) ∂μ) = ENNReal.ofReal (raw j : ℝ))
    (hn : ∀ j ≤ 6, 0 ≤ raw j) :
    Integrable (fun z ↦ ∑ j ∈ Finset.range 7, (coeff j : ℝ) * X z ^ j) μ ∧
    (∫ z, ∑ j ∈ Finset.range 7, (coeff j : ℝ) * X z ^ j ∂μ) =
      (((List.range 7).map fun j ↦ coeff j * raw j).sum : ℚ) := by
  have ht (j : ℕ) (hj : j ∈ Finset.range 7) : Integrable (fun z ↦ X z ^ j) μ ∧
      (∫ z, X z ^ j ∂μ) = (raw j : ℝ) := by
    have hj' : j ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ha : ∀ᵐ z ∂μ, 0 ≤ X z ^ j := hp.mono fun _ hz ↦ pow_nonneg hz.le _
    have hM := (hm.pow_const j).aestronglyMeasurable (μ := μ)
    refine ⟨⟨hM, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (ha.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hr j hj']
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae ha hM, hr j hj', ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hn j hj'))]
  have hi (j : ℕ) (hj : j ∈ Finset.range 7) :
      Integrable (fun z ↦ (coeff j : ℝ) * X z ^ j) μ := (ht j hj).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, (ht j hj).2, Function.comp_apply, Rat.cast_mul]

theorem angular_bound (hm : Measurable X) (hp : ∀ᵐ z ∂μ, 0 < X z) (raw : ℕ → ℚ)
    (hr : ∀ j ≤ 6, (∫⁻ z, ENNReal.ofReal (X z ^ j) ∂μ) = ENNReal.ofReal (raw j : ℝ))
    (hn : ∀ j ≤ 6, 0 ≤ raw j)
    (hb : (∫⁻ z, ENNReal.ofReal ((X z ^ (6 : ℕ))⁻¹) ∂μ) ≤ ENNReal.ofReal 6) :
    (∫⁻ z, ENNReal.ofReal (X z ^ (-(8 / 3 : ℝ))) ∂μ) ≤ ENNReal.ofReal (upper raw : ℝ) := by
  let P (z : Ω) := ∑ j ∈ Finset.range 7, (coeff j : ℝ) * X z ^ j
  let R (z : Ω) := (X z ^ (6 : ℕ))⁻¹
  obtain ⟨hi, he⟩ := polynomial_mean hm hp raw hr hn
  have hnn : ∀ᵐ z ∂μ, 0 ≤ R z := hp.mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hR : Integrable R μ := by
    refine ⟨(hm.pow_const (6 : ℕ)).inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hnn.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have h6 : (∫ z, R z ∂μ) ≤ 6 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hR hnn] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hb
  have hl : ∀ᵐ z ∂μ, X z ^ (-(8 / 3 : ℝ)) ≤ P z + R z / 4000 := hp.mono fun _ h ↦ envelope h
  have hN : ∀ᵐ z ∂μ, 0 ≤ P z + R z / 4000 :=
    (hp.and hl).mono fun _ h ↦ (Real.rpow_nonneg h.1.le _).trans h.2
  refine (lintegral_mono_ae (hl.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)).trans ?_
  have hsum : Integrable (fun z ↦ P z + R z / 4000) μ := hi.add (hR.div_const 4000)
  rw [← ofReal_integral_eq_lintegral_ofReal hsum hN]
  unfold P
  apply ENNReal.ofReal_le_ofReal
  rw [integral_add hi (hR.div_const _), integral_div, he, upper, Rat.cast_add, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_ofNat]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h6 (by norm_num))

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
