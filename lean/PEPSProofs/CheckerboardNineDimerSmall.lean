import PEPSProofs.CheckerboardNineDimerNumeric
import PEPSProofs.CheckerboardNineDimerBeta

/-! The remaining (1,1) pairs have endpoint shapes (18,18) and (9,18).
Bound the remainder by the order-15 Beta moment of the 18-row endpoint. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem beta_fifteen :
    (9 : ℝ) ^ (-(15 : ℝ)) * (Real.Gamma 3 * Real.Gamma 162 /
      (Real.Gamma 18 * Real.Gamma 147)) ≤ 20000 := by
  norm_num [Real.rpow_neg]

theorem inverse_integral {a : ℕ} (ha : 0 < a) :
    Integrable (fun z ↦ (angle z ^ 15)⁻¹) (measure a 18) ∧
      (∫ z, (angle z ^ 15)⁻¹ ∂measure a 18) ≤ 20000 := by
  let f (z : Draw a 18) := (angle z ^ 15)⁻¹
  have hf : Measurable f := (measurable_gaussianWishartAngular.pow_const _).inv
  have hpos := gaussianWishartAngular_ae_pos (I := Fin 9) ha (by decide : 0 < 18)
  have hn : 0 ≤ᵐ[measure a 18] f := hpos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have he :
      (fun z : Draw a 18 ↦ ENNReal.ofReal (angle z ^ (-(15 : ℝ)))) =ᵐ[measure a 18]
        fun z ↦ ENNReal.ofReal (f z) := by
    filter_upwards [hpos] with z hz
    simp only [f, angle, Real.rpow_neg hz.le, Real.rpow_ofNat]
  have h := gaussianWishartAngular_inverse_nat_le (I := Fin 9) ha (by decide : 15 < 18) (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceMul] at h
  change (∫⁻ z : Draw a 18, ENNReal.ofReal (angle z ^ (-(15 : ℝ))) ∂measure a 18) ≤ _ at h
  rw [lintegral_congr_ae he, ← ENNReal.ofReal_mul (by positivity)] at h
  have hb : (∫⁻ z, ENNReal.ofReal (f z) ∂measure a 18) ≤ ENNReal.ofReal 20000 := by
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    convert beta_fifteen using 1
    norm_num
  have hi : HasFiniteIntegral f (measure a 18) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hn.mono fun _ h ↦ Real.enorm_eq_ofReal h)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by norm_num))

theorem angle_fourth {a : ℕ} (ha : 9 ≤ a) :
    (∫⁻ z : Draw a 18, ENNReal.ofReal (angle z ^ (-(4 : ℝ))) ∂measure a 18) ≤
      ENNReal.ofReal ((polyMoment a 18 : ℝ) + 20000 / (2 * 8 ^ 11)) := by
  let f (z : Draw a 18) := polynomial (angle z) + (angle z ^ 15)⁻¹ / (2 * 8 ^ 11)
  obtain ⟨hp, he⟩ := polynomial_integral ha (by decide : 9 ≤ 18)
  obtain ⟨hi, hb⟩ := inverse_integral (by omega : 0 < a)
  have hf : Integrable f (measure a 18) := hp.add (hi.div_const _)
  have hpos : ∀ᵐ z ∂measure a 18, 0 < angle z :=
    gaussianWishartAngular_ae_pos (I := Fin 9) (by omega) (by decide)
  have hn : 0 ≤ᵐ[measure a 18] f :=
    hpos.mono fun _ h ↦ (by positivity : 0 ≤ (_ ^ 4 : ℝ)⁻¹).trans (angular_majorant h)
  refine le_trans (b := ∫⁻ z, ENNReal.ofReal (f z) ∂measure a 18) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hpos] with z hz
    rw [Real.rpow_neg hz.le, Real.rpow_ofNat]
    exact ENNReal.ofReal_le_ofReal (angular_majorant hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [integral_add hp (hi.div_const _), he, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hb (by norm_num))

theorem small_price {a : ℕ} (ha : a = 9 ∨ a = 18) :
    inverseFourth (a * 9 : ℕ) * inverseFourth (18 * 9 : ℕ) *
        ((polyCap a : ℝ) + 20000 / (2 * 8 ^ 11)) ≤ (pairCap a : ℝ) := by
  rcases ha with rfl | rfl <;> norm_num [inverseFourth, polyCap, pairCap]

theorem small_dimer {a : ℕ} (ha : a = 9 ∨ a = 18) :
    readoutDimerDimensionMoment a 18 9 4 ≤ ENNReal.ofReal (pairCap a : ℝ) := by
  have ha' : 0 < a := by omega
  have h₁ : 4 < a * 9 := by omega
  have h₂ : 4 < 18 * 9 := by decide
  have hu := zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast h₁ : 4 < ((a * 9 : ℕ) : ℝ)))
  have hv := zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast h₂ : 4 < ((18 * 9 : ℕ) : ℝ)))
  rw [readoutDimerDimensionMoment_eq_frobenius ha' (by decide) (by decide) (by norm_num),
    gaussianDimerFrobenius_rpow_lintegral ha' (by decide), radial_fourth h₁,
    radial_fourth h₂, gamma_fourth h₁, gamma_fourth h₂, ← ENNReal.ofReal_mul hu]
  refine (mul_le_mul' le_rfl (angle_fourth (by omega : 9 ≤ a))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hu hv)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg hu hv)) (small_price ha)
  exact_mod_cast poly_checked ha

end PEPSProofs.ReadoutBorn.CheckerboardNine
