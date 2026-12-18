import PEPSProofs.ReadoutDeletionEightDimerInverseMoments
import PEPSProofs.ReadoutDeletionEightDimerRounding

/-! Analytic validation of the rational inverse-square and inverse-cube
dimer bounds. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private abbrev DimerSample (a b : ℕ) := Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6)
private abbrev dimerLaw (a b : ℕ) : Measure (DimerSample a b) :=
  (law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))

private def centerTable (a b : ℕ) : ℕ → ℚ :=
  fun m ↦ centralMoment m (((List.range 21).map (angularMoment a b)).toArray)

private def dimerTaylorBound (a b t : ℕ) : ℚ :=
  let polynomial := ((List.range 10).map fun j ↦
    (Nat.choose (t + j - 1) j : ℚ) * centerTable a b j).sum
  let correction := ((List.range t).map fun j ↦
    (Nat.choose (9 + j) j : ℚ) * sqrtUpper (centerTable a b 20 * dimerBetaBound b (2 * (t - j)))).sum
  polynomial + correction

private theorem sqrt_integral_remainder_le {a b m : ℕ}
    (ha : 6 ≤ a) (hb : 6 ≤ b) (hm : m < b) :
    Real.sqrt (∫ z : DimerSample a b, (1 - gaussianWishartAngular z.1 z.2) ^ 20 ∂dimerLaw a b) *
      Real.sqrt (∫ z : DimerSample a b, (gaussianWishartAngular z.1 z.2 ^ m)⁻¹ ∂dimerLaw a b) ≤
      (sqrtUpper (centerTable a b 20 * dimerBetaBound b m) : ℝ) := by
  have hC := (centralMoment_eq_integral ha hb (m := 20) (by decide)).2
  change (∫ z : DimerSample a b, (1 - gaussianWishartAngular z.1 z.2) ^ 20 ∂dimerLaw a b) =
    (centerTable a b 20 : ℝ) at hC
  have hN : 0 ≤ (centerTable a b 20 : ℝ) := by
    rw [← hC]
    exact integral_nonneg fun _ ↦ by positivity
  have hNN : 0 ≤ centerTable a b 20 := by exact_mod_cast hN
  have hB : 0 ≤ dimerBetaBound b m := by
    unfold dimerBetaBound
    positivity
  have hInv := (inverseAngular_le_dimerBetaBound (a := a) (by omega) hm).2
  rw [hC, ← Real.sqrt_mul hN]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv hN)).trans ?_
  simpa only [Rat.cast_mul] using sqrt_le_sqrtUpper (mul_nonneg hNN hB)

private theorem inverseAngular_memLp_two {a b m : ℕ} (ha : 0 < a) (hb : 2 * m < b) :
    MemLp (fun z : DimerSample a b ↦ (gaussianWishartAngular z.1 z.2 ^ m)⁻¹) 2 (dimerLaw a b) := by
  have hm : Measurable (fun z : DimerSample a b ↦ (gaussianWishartAngular z.1 z.2 ^ m)⁻¹) :=
    (measurable_gaussianWishartAngular.pow_const _).inv
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simpa only [← inv_pow, ← pow_mul, Nat.mul_comm m 2] using
    (inverseAngular_le_dimerBetaBound (a := a) ha hb).1

private theorem dimerCenter_memLp_two {a b : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) :
    MemLp (fun z : DimerSample a b ↦ (1 - gaussianWishartAngular z.1 z.2) ^ (10 : ℕ)) 2 (dimerLaw a b) := by
  have hm : Measurable (fun z : DimerSample a b ↦ (1 - gaussianWishartAngular z.1 z.2) ^ (10 : ℕ)) :=
    ((measurable_const.sub measurable_gaussianWishartAngular).pow_const _)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simpa only [← pow_mul, show 10 * 2 = 20 by decide] using
    (centralMoment_eq_integral ha hb (m := 20) (by decide)).1

private theorem dimer_remainder_two (r : ℕ → ℚ) :
    (((List.range 2).map fun j ↦ (Nat.choose (9 + j) j : ℚ) * r (2 * (2 - j))).sum : ℝ) =
      (r 4 : ℝ) + 10 * (r 2 : ℝ) := by
  norm_num [List.range, List.range.loop, Nat.choose]

private theorem dimer_remainder_three (r : ℕ → ℚ) :
    (((List.range 3).map fun j ↦ (Nat.choose (9 + j) j : ℚ) * r (2 * (3 - j))).sum : ℝ) =
      (r 6 : ℝ) + 10 * (r 4 : ℝ) + 55 * (r 2 : ℝ) := by
  norm_num [List.range, List.range.loop, Nat.choose]
  ring

set_option maxRecDepth 2048 in
private theorem inverseAngular_le_dimerTaylorBound {a b : ℕ} (ha : 6 ≤ a) (hb : 6 < b) (t : ℕ)
    (ht : t = 2 ∨ t = 3) :
    (∫ z : DimerSample a b, (gaussianWishartAngular z.1 z.2 ^ t)⁻¹ ∂dimerLaw a b) ≤
      (dimerTaylorBound a b t : ℝ) := by
  let μ := dimerLaw a b
  let X (z : DimerSample a b) := gaussianWishartAngular z.1 z.2
  have hX := gaussianWishartAngular_ae_pos (I := Fin 6) (by omega : 0 < a) (by omega : 0 < b)
  have hPoly := dimerTaylor_eq_integral ha hb.le t
  have hCenter := dimerCenter_memLp_two ha hb.le
  have hOne : MemLp (fun z : DimerSample a b ↦ (X z)⁻¹) 2 μ := by
    simpa only [μ, X, pow_one] using
      inverseAngular_memLp_two (a := a) (m := 1) (by omega) (by omega : 2 * 1 < b)
  have hTwo := inverseAngular_memLp_two (a := a) (m := 2) (by omega) (by omega : 2 * 2 < b)
  have hThree := inverseAngular_memLp_two (a := a) (m := 3) (by omega) (by omega : 2 * 3 < b)
  have hβ2 := sqrt_integral_remainder_le ha hb.le (by omega : 2 < b)
  have hβ4 := sqrt_integral_remainder_le ha hb.le (by omega : 4 < b)
  have hβ6 := sqrt_integral_remainder_le ha hb.le hb
  rcases ht with rfl | rfl
  · have hT := readoutDimer_inverse_second_le μ X hX hPoly.1 hCenter hOne hTwo
    refine hT.trans ?_
    unfold μ X at hT ⊢
    rw [hPoly.2]
    simp only [dimerTaylorBound, Rat.cast_add]
    rw [dimer_remainder_two (fun k ↦ sqrtUpper (centerTable a b 20 * dimerBetaBound b k)),
      mul_add, mul_left_comm _ 10]
    exact add_le_add_right (add_le_add hβ4 (mul_le_mul_of_nonneg_left hβ2 (by norm_num : 0 ≤ (10 : ℝ)))) _
  · have hT := readoutDimer_inverse_third_le μ X hX hPoly.1 hCenter hOne hTwo hThree
    refine hT.trans ?_
    unfold μ X at hT ⊢
    rw [hPoly.2]
    simp only [dimerTaylorBound, Rat.cast_add]
    rw [dimer_remainder_three (fun k ↦ sqrtUpper (centerTable a b 20 * dimerBetaBound b k)),
      mul_add, mul_add, mul_left_comm _ 10, mul_left_comm _ 55]
    exact add_le_add_right (add_le_add (add_le_add hβ6 (mul_le_mul_of_nonneg_left hβ4 (by norm_num : 0 ≤ (10 : ℝ))))
      (mul_le_mul_of_nonneg_left hβ2 (by norm_num : 0 ≤ (55 : ℝ)))) _

/-- The certified inverse dimer moment bound is nonnegative at the
two orders used in the interpolation. -/
theorem pairUpper_nonneg {a b : ℕ} (ha : 6 ≤ a) (hb : 6 < b) (t : ℕ) (ht : t = 2 ∨ t = 3) :
    0 ≤ (pairUpper a b t : ℝ) := by
  have hPos := gaussianWishartAngular_ae_pos (I := Fin 6) (by omega : 0 < a) (by omega : 0 < b)
  have hNN : 0 ≤ᵐ[dimerLaw a b] fun z : DimerSample a b ↦ (gaussianWishartAngular z.1 z.2 ^ t)⁻¹ :=
    hPos.mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hBound := (integral_nonneg_of_ae hNN).trans (inverseAngular_le_dimerTaylorBound ha hb t ht)
  change 0 ≤ ((radial (6 * a) t * radial (6 * b) t * dimerTaylorBound a b t : ℚ) : ℝ)
  simp only [Rat.cast_mul]
  exact mul_nonneg (mul_nonneg (by unfold radial; positivity) (by unfold radial; positivity)) hBound

/-- The executable bound for orders two and three holds for the
original normalized Gaussian Frobenius dimer product. -/
theorem inverseFrobenius_le_pairUpper {a b : ℕ} (ha : 6 ≤ a) (hb : 6 < b) (t : ℕ)
    (ht : t = 2 ∨ t = 3) :
    (∫⁻ z : DimerSample a b, ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(t : ℝ)))
      ∂dimerLaw a b) ≤ ENNReal.ofReal (pairUpper a b t : ℝ) := by
  have hβ : t < b := by omega
  have hPos := gaussianWishartAngular_ae_pos (I := Fin 6) (by omega : 0 < a) (by omega : 0 < b)
  let f (z : DimerSample a b) := (gaussianWishartAngular z.1 z.2 ^ t)⁻¹
  have hf : Integrable f (dimerLaw a b) := (inverseAngular_le_dimerBetaBound (by omega : 0 < a) hβ).1
  have hNN : 0 ≤ᵐ[dimerLaw a b] f := hPos.mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hEq :
      (fun z : DimerSample a b ↦ ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ (-(t : ℝ)))) =ᵐ[dimerLaw a b]
        fun z ↦ ENNReal.ofReal (f z) := by
    filter_upwards [hPos] with z hz
    simp only [f, Real.rpow_neg hz.le, Real.rpow_natCast]
  have hA := inverseRadial_eq_radial (p := a) (m := t) (by omega)
  have hB := inverseRadial_eq_radial (p := b) (m := t) (by omega)
  have hFa : 0 ≤ (radial (6 * a) t : ℝ) := by unfold radial; positivity
  have hFb : 0 ≤ (radial (6 * b) t : ℝ) := by unfold radial; positivity
  rw [gaussianDimerFrobenius_rpow_lintegral (by omega : 0 < a) (by omega : 0 < b),
    hA, hB, lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hf hNN]
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (inverseAngular_le_dimerTaylorBound ha hb t ht))).trans_eq ?_
  rw [← ENNReal.ofReal_mul hFa, ← ENNReal.ofReal_mul (mul_nonneg hFa hFb)]
  change _ = ENNReal.ofReal ((radial (6 * a) t * radial (6 * b) t * dimerTaylorBound a b t : ℚ) : ℝ)
  simp only [Rat.cast_mul]

end PEPSProofs.ReadoutBorn.EightDimerCertificate
