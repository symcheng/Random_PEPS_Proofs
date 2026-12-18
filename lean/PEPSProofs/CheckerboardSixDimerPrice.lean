import PEPSProofs.CheckerboardSixDimerTaylor

/-! Rational reduction of the six-row angular price. The inputs are
the signed moments at orders 0 through 11 and the 24th moment of the
same shifted variable. Only the last input may be an upper bound. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenDimerCertificate (inverseTaylorCoeff)
open EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)

def sixDimerPolynomialQ (M : ℕ → ℚ) : ℚ :=
  ((List.range 12).map fun i ↦ inverseTaylorCoeff (8 / 3) i * M i).sum

theorem sixDimerPolynomialQ_eq {b : ℕ} (hb : 0 < b) (g : Fin 3) (c : ℚ) (hc : 1 ≤ c)
    (M : ℕ → ℚ) (hm : ∀ i < 12, (∫ t, (1 - t) ^ i ∂sixDimerShiftLaw b c g) = (M i : ℝ)) :
    (∫ t, sixDimerTaylor t ∂sixDimerShiftLaw b c g) = (sixDimerPolynomialQ M : ℝ) := by
  have hInt (i : ℕ) (_ : i ∈ Finset.range 12) :
      Integrable (fun t ↦ (inverseTaylorCoeff (8 / 3) i : ℝ) * (1 - t) ^ i)
        (sixDimerShiftLaw b c g) := sixDimerShiftLaw_integrable hb c hc g (by fun_prop)
  unfold sixDimerTaylor sixDimerPolynomialQ
  rw [integral_finsetSum _ hInt, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul, hm i (Finset.mem_range.mp hi)]
  simp only [Function.comp_apply, Rat.cast_mul]

/-- Combine the two square roots in each Cauchy–Schwarz term
before using the existing rational upward rounding. -/
def sixDimerCorrectionQ (b : ℕ) (g : Fin 3) (c u : ℚ) : ℚ :=
  ∑ r : Fin 3, (Nat.choose (11 + r.val) r.val : ℚ) *
    sqrtUpper (max u 0 * max (sixDimerRemainderQ b (2 ^ g.val) (2 * (3 - r.val)) c) 0)

theorem sixDimerCorrection_le_Q {b : ℕ} (hb : 0 < b) (g : Fin 3) (c : ℚ) (hc : 1 ≤ c)
    (u : ℚ) (hu : (∫ t, (1 - t) ^ 24 ∂sixDimerShiftLaw b c g) ≤ (u : ℝ)) :
    (sixDimerCorrection b g c).toReal ≤ (sixDimerCorrectionQ b g c u : ℝ) := by
  have hi : Integrable (fun t : ℝ ↦ (1 - t) ^ 24) (sixDimerShiftLaw b c g) :=
    sixDimerShiftLaw_integrable hb c hc g (by fun_prop)
  have hnn : 0 ≤ᵐ[sixDimerShiftLaw b c g] (fun t : ℝ ↦ (1 - t) ^ 24) :=
    Filter.Eventually.of_forall fun _ ↦ by dsimp; positivity
  unfold sixDimerCorrection sixDimerCorrectionQ
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)),
    Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal',
    Rat.cast_mul, Rat.cast_natCast, mul_left_comm, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (integral_nonneg_of_ae hnn)]
  refine mul_le_mul_of_nonneg_left (le_trans (Real.sqrt_le_sqrt ?_)
    (sqrt_le_sqrtUpper (mul_nonneg (le_max_right _ _) (le_max_right _ _)))) (by positivity)
  rw [Rat.cast_mul, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
  exact mul_le_mul_of_nonneg_right (hu.trans (le_max_left _ _)) (le_max_right _ _)

def sixDimerShiftedPriceQ (b : ℕ) (g : Fin 3) (c : ℚ) (M : ℕ → ℚ) : ℚ :=
  sixDimerPolynomialQ M + 1701 / 1000 * sixDimerCorrectionQ b g c (M 24)

/-- A certificate for the ordinary moments suffices for the complete
shifted angular price. No inverse-moment data are assumed. -/
theorem sixDimer_shifted_price (p : Fin 2) (j g : Fin 3) (c : ℚ) (hc : 1 ≤ c) (M : ℕ → ℚ) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let μ := sixDimerShiftLaw b c g
    (∀ i < 12, (∫ t, (1 - t) ^ i ∂μ) = (M i : ℝ)) →
    (∫ t, (1 - t) ^ 24 ∂μ) ≤ (M 24 : ℝ) →
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (sixDimerShiftedPriceQ b g c M : ℝ) := by
  intro b μ hm hu
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hInt, hle⟩ := sixDimer_shifted_eightThird p j g c hc
  have hnn : 0 ≤ᵐ[μ] (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) :=
    (sixDimerShiftLaw_support hb c hc g).mono fun _ h ↦ Real.rpow_nonneg h.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  rw [sixDimerPolynomialQ_eq hb g c hc M hm, sixDimerShiftedPriceQ, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sixDimerCorrection_le_Q hb g c hc _ hu) (by norm_num))

theorem sixDimer_angle_unshift {b : ℕ} (hb : 0 < b) (g : Fin 3) (c : ℚ) (hc : 0 < c) :
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 g) =
      ENNReal.ofReal ((c : ℝ) ^ (-(8 / 3 : ℝ))) *
      ∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b c g := by
  have hc' : 0 < (c : ℝ) := Rat.cast_pos.mpr hc
  have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))) := by fun_prop
  have hd : Measurable (fun t : ℝ ↦ t / (c : ℝ)) := measurable_id.div_const _
  rw [← sixDimerShiftLaw_map b c g, lintegral_map hf hd,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [sixDimerShiftLaw_support hb 1 le_rfl g] with t ht
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc'.le _),
    ← Real.mul_rpow hc'.le (div_nonneg ht.1.le hc'.le), mul_div_cancel₀ t hc'.ne']

/-- Indices for the five centers 1, 1.05, 1.10, 1.15 and 1.20 in
checkerboard_six_three_data.json. The row index selects 3 or 4 physical
rows, followed by the white exponent minus one and the gift count. -/
def sixDimerCenterIndex (p : Fin 2) (j g : Fin 3) : Fin 5 :=
  match j.val, g.val with
  | 0, 0 => 2
  | 0, _ => if p.val = 0 then 4 else 3
  | 1, 1 => 1
  | _, 2 => 2
  | _, _ => 0

def sixDimerCenter (i : Fin 5) : ℚ := (20 + i.val : ℚ) / 20

/-- Upward 12-place enclosures of the factor c^(-8/3), verified by cubing. -/
def sixDimerScaleQ (i : Fin 5) : ℚ :=
  let n : ℕ := match i.val with
    | 0 => 1000000000001
    | 1 => 878001388028
    | 2 => 775567329419
    | 3 => 688872887760
    | _ => 614964449759
  (n : ℚ) / 10 ^ 12

theorem sixDimerScaleQ_check : ∀ i : Fin 5, 1 ≤ sixDimerCenter i ∧ 0 ≤ sixDimerScaleQ i ∧
    (sixDimerCenter i ^ 8)⁻¹ ≤ sixDimerScaleQ i ^ 3 := by
  decide +kernel

theorem sixDimerScaleQ_upper (i : Fin 5) :
    (sixDimerCenter i : ℝ) ^ (-(8 / 3 : ℝ)) ≤ (sixDimerScaleQ i : ℝ) := by
  obtain ⟨hc, hs, h⟩ := sixDimerScaleQ_check i
  have hc' : 0 < (sixDimerCenter i : ℝ) := Rat.cast_pos.mpr (zero_lt_one.trans_le hc)
  have hs' : 0 ≤ (sixDimerScaleQ i : ℝ) := Rat.cast_nonneg.mpr hs
  apply (pow_le_pow_iff_left₀ (by positivity) hs' (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc'.le,
    show -(8 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = -((8 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hc'.le, Real.rpow_natCast]
  exact_mod_cast h

/-- Price of the original, unshifted angular factor in each six-row case.
This does not include the two Gaussian radial factors. -/
def sixDimerAnglePriceQ (p : Fin 2) (j g : Fin 3) (M : ℕ → ℚ) : ℚ :=
  let i := sixDimerCenterIndex p j g
  sixDimerScaleQ i * sixDimerShiftedPriceQ ((3 + p.val) * 6 ^ (j.val + 1)) g (sixDimerCenter i) M

theorem sixDimer_angle_price (p : Fin 2) (j g : Fin 3) (M : ℕ → ℚ) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let μ := sixDimerShiftLaw b (sixDimerCenter (sixDimerCenterIndex p j g)) g
    (∀ k < 12, (∫ t, (1 - t) ^ k ∂μ) = (M k : ℝ)) →
    (∫ t, (1 - t) ^ 24 ∂μ) ≤ (M 24 : ℝ) →
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 g) ≤
      ENNReal.ofReal (sixDimerAnglePriceQ p j g M : ℝ) := by
  intro b μ hm hu
  let i := sixDimerCenterIndex p j g
  have hb : 0 < b := by unfold b; positivity
  have hc := (sixDimerScaleQ_check i).1
  have hs : 0 ≤ (sixDimerScaleQ i : ℝ) := Rat.cast_nonneg.mpr (sixDimerScaleQ_check i).2.1
  rw [sixDimer_angle_unshift hb g _ (zero_lt_one.trans_le hc)]
  unfold sixDimerAnglePriceQ
  dsimp only
  rw [Rat.cast_mul, ENNReal.ofReal_mul hs]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sixDimerScaleQ_upper i))
    (sixDimer_shifted_price p j g _ hc M hm hu)

end PEPSProofs.ReadoutBorn
