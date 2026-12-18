import PEPSProofs.CheckerboardEightAngular
import PEPSProofs.CheckerboardNineDimerBeta

/-! Control the Taylor remainder by the fifteenth inverse angular moment.
The second endpoint has 16 rows even when the first has only eight. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal
open CheckerboardNine (polynomial angular_majorant)

def polyCap (a : ℕ) : ℚ := if a = 8 then 107992 / 100000 else 103891 / 100000

def pairCap (a : ℕ) : ℚ := if a = 8 then 13717 / 10000 else 1217 / 1000

def SmallChecked : Prop := ∀ a : ℕ, a = 8 ∨ a = 16 → polyMoment a ≤ polyCap a

theorem beta_fifteen :
    (8 : ℝ) ^ (-(15 : ℝ)) * (Real.Gamma 1 * Real.Gamma 128 /
      (Real.Gamma 16 * Real.Gamma 113)) ≤ 400000 := by
  norm_num [Real.rpow_neg]

theorem inverse_integral {a : ℕ} (ha : 0 < a) :
    Integrable (fun z ↦ (angle z ^ 15)⁻¹) (measure a 16) ∧
      (∫ z, (angle z ^ 15)⁻¹ ∂measure a 16) ≤ 400000 := by
  let f (z : Draw a 16) := (angle z ^ 15)⁻¹
  have hf : Measurable f := (measurable_gaussianWishartAngular.pow_const _).inv
  have hpos := gaussianWishartAngular_ae_pos (I := Fin 8) ha (by decide : 0 < 16)
  have hn : 0 ≤ᵐ[measure a 16] f := hpos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have he :
      (fun z : Draw a 16 ↦ ENNReal.ofReal (angle z ^ (-(15 : ℝ)))) =ᵐ[measure a 16]
        fun z ↦ ENNReal.ofReal (f z) := by
    filter_upwards [hpos] with z hz
    simp only [f, angle, Real.rpow_neg hz.le, Real.rpow_ofNat]
  have h := gaussianWishartAngular_inverse_nat_le (I := Fin 8) ha (by decide : 15 < 16) (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceMul] at h
  change (∫⁻ z : Draw a 16, ENNReal.ofReal (angle z ^ (-(15 : ℝ))) ∂measure a 16) ≤ _ at h
  rw [lintegral_congr_ae he, ← ENNReal.ofReal_mul (by positivity)] at h
  have hb : (∫⁻ z, ENNReal.ofReal (f z) ∂measure a 16) ≤ ENNReal.ofReal 400000 := by
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    convert beta_fifteen using 1
    norm_num
  have hi : HasFiniteIntegral f (measure a 16) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hn.mono fun _ h ↦ Real.enorm_eq_ofReal h)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by norm_num))

theorem angle_fourth {a : ℕ} (ha : 8 ≤ a) :
    (∫⁻ z : Draw a 16, ENNReal.ofReal (angle z ^ (-(4 : ℝ))) ∂measure a 16) ≤
      ENNReal.ofReal ((polyMoment a : ℝ) + 400000 / (2 * 8 ^ 11)) := by
  let f (z : Draw a 16) := polynomial (angle z) + (angle z ^ 15)⁻¹ / (2 * 8 ^ 11)
  obtain ⟨hp, he⟩ := poly_integral ha
  obtain ⟨hi, hb⟩ := inverse_integral (by omega : 0 < a)
  have hf : Integrable f (measure a 16) := hp.add (hi.div_const _)
  have hpos : ∀ᵐ z ∂measure a 16, 0 < angle z :=
    gaussianWishartAngular_ae_pos (I := Fin 8) (by omega) (by decide)
  have hn : 0 ≤ᵐ[measure a 16] f :=
    hpos.mono fun _ h ↦ (by positivity : 0 ≤ (_ ^ 4 : ℝ)⁻¹).trans (angular_majorant h)
  refine le_trans (b := ∫⁻ z, ENNReal.ofReal (f z) ∂measure a 16) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hpos] with z hz
    rw [Real.rpow_neg hz.le, Real.rpow_ofNat]
    exact ENNReal.ofReal_le_ofReal (angular_majorant hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [integral_add hp (hi.div_const _), he, integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hb (by norm_num))

theorem small_price {a : ℕ} (ha : a = 8 ∨ a = 16) :
    inverseFourth (a * 8 : ℕ) * inverseFourth (16 * 8 : ℕ) *
        ((polyCap a : ℝ) + 400000 / (2 * 8 ^ 11)) ≤ (pairCap a : ℝ) := by
  rcases ha with rfl | rfl <;> norm_num [inverseFourth, polyCap, pairCap]

theorem small_dimer (ht : SmallChecked) {a : ℕ} (ha : a = 8 ∨ a = 16) :
    readoutDimerDimensionMoment a 16 8 4 ≤ ENNReal.ofReal (pairCap a : ℝ) := by
  have ha' : 0 < a := by omega
  have h₁ : 4 < a * 8 := by omega
  have h₂ : 4 < 16 * 8 := by decide
  have hu := zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast h₁ : 4 < ((a * 8 : ℕ) : ℝ)))
  have hv := zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast h₂ : 4 < ((16 * 8 : ℕ) : ℝ)))
  rw [readoutDimerDimensionMoment_eq_frobenius ha' (by decide) (by decide) (by norm_num),
    gaussianDimerFrobenius_rpow_lintegral ha' (by decide), CheckerboardNine.radial_fourth h₁,
    CheckerboardNine.radial_fourth h₂, CheckerboardNine.gamma_fourth h₁,
    CheckerboardNine.gamma_fourth h₂, ← ENNReal.ofReal_mul hu]
  refine (mul_le_mul' le_rfl (angle_fourth (by omega : 8 ≤ a))).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hu hv)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (mul_nonneg hu hv)) (small_price ha)
  exact_mod_cast ht a ha

end PEPSProofs.ReadoutBorn.CheckerboardEight
