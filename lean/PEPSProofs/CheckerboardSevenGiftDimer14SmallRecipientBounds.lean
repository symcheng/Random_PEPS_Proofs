import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientEnvelope
import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientRawTable

/-! The shifted envelope controls the seven-row narrow dimer using
moments of degree at most sixteen and an inverse sixth moment. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)

private def center : ℝ := narrowSevenRowTaylorCenter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {angle : Ω → ℝ}

private def Y (angle : Ω → ℝ) (z : Ω) : ℝ := angle z / center

private theorem center_pos : 0 < center := by norm_num [center, narrowSevenRowTaylorCenter]

private theorem measurable_Y (hMeas : Measurable angle) : Measurable (Y angle) :=
  hMeas.div_const _

private theorem Y_pos_ae (hPos : ∀ᵐ z ∂μ, 0 < angle z) : ∀ᵐ z ∂μ, 0 < Y angle z :=
  hPos.mono fun _ hz ↦ div_pos hz center_pos

private theorem narrowSevenRowShiftedMoment_eq_integral (hMeas : Measurable angle)
    (hPos : ∀ᵐ z ∂μ, 0 < angle z) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : Ω, ENNReal.ofReal (angle z ^ j) ∂μ) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z : Ω ↦ (1 - Y angle z) ^ k) μ ∧
      (∫ z : Ω, (1 - Y angle z) ^ k ∂μ) = (narrowSevenRowShiftedMoment raw k : ℝ) := by
  have hNat (j : ℕ) (hj : j ≤ 16) : Integrable (fun z : Ω ↦ angle z ^ j) μ ∧
      (∫ z : Ω, angle z ^ j ∂μ) = (raw j : ℝ) := by
    have hM : Measurable (fun z : Ω ↦ angle z ^ j) := hMeas.pow_const j
    have hNN : ∀ᵐ z : Ω ∂μ, 0 ≤ angle z ^ j :=
      hPos.mono fun _ hz ↦ pow_nonneg hz.le _
    have hInt : Integrable (fun z : Ω ↦ angle z ^ j) μ := by
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hRaw j hj]
      exact ENNReal.ofReal_lt_top
    refine ⟨hInt, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hNN hM.aestronglyMeasurable, hRaw j hj,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hRaw₀ j hj))]
  let f (j : ℕ) (z : Ω) := (Nat.choose k j : ℝ) * (-center⁻¹) ^ j * angle z ^ j
  have hj₁ (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : j ≤ 16 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
  have hInt (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : Integrable (f j) μ :=
    (hNat j (hj₁ j hj)).1.const_mul _
  have hBin (z : Ω) : (1 - Y angle z) ^ k = ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - Y angle z = (-center⁻¹) * angle z + 1 by unfold Y; rw [div_eq_mul_inv]; ring,
      add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt]
  unfold narrowSevenRowShiftedMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  unfold f
  rw [integral_const_mul, (hNat j (hj₁ j hj)).2]
  simp only [center, Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_inv]

private theorem narrowSevenRowShiftedInverseSix (hMeas : Measurable angle)
    (B : ℚ) (hB : 0 ≤ B)
    (hInv : (∫⁻ z, ENNReal.ofReal ((angle z ^ (6 : ℕ))⁻¹) ∂μ) ≤ ENNReal.ofReal (B : ℝ)) :
    Integrable (fun z ↦ (Y angle z ^ (6 : ℕ))⁻¹) μ ∧
      (∫ z, (Y angle z ^ (6 : ℕ))⁻¹ ∂μ) ≤ ((narrowSevenRowTaylorCenter ^ (6 : ℕ) * B : ℚ) : ℝ) := by
  let g (z : Ω) : ℝ := (angle z ^ (6 : ℕ))⁻¹
  have hM : Measurable g := (hMeas.pow_const _).inv
  have hNN : ∀ z, 0 ≤ g z := fun z ↦ by unfold g; positivity
  have hInt : Integrable g μ := by
    refine ⟨hM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm,
      lintegral_congr_ae (ae_of_all _ fun z ↦ Real.enorm_eq_ofReal (hNN z))]
    exact hInv.trans_lt ENNReal.ofReal_lt_top
  have hBound : (∫ z, g z ∂μ) ≤ (B : ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNN) hM.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hB)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hInv
  have hScale (z : Ω) : (Y angle z ^ (6 : ℕ))⁻¹ = center ^ (6 : ℕ) * g z := by
    unfold Y g
    rw [div_pow, inv_div, div_eq_mul_inv]
  simp_rw [hScale]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul]
  simpa only [center, Rat.cast_mul, Rat.cast_pow] using
    mul_le_mul_of_nonneg_left hBound (pow_nonneg center_pos.le 6)

private theorem narrowSevenRowScale_le :
    center ^ (-(8 / 3 : ℝ)) ≤ (narrowSevenRowScaleUpper : ℝ) := by
  have hCube : (center ^ (-(8 / 3 : ℝ))) ^ (3 : ℕ) = (center ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul center_pos.le,
      show (-(8 / 3 : ℝ)) * (3 : ℕ) = -(8 : ℝ) by norm_num, Real.rpow_neg center_pos.le]
    rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
  have hBound : (center ^ (8 : ℕ))⁻¹ ≤ (narrowSevenRowScaleUpper : ℝ) ^ (3 : ℕ) := by
    simpa only [center, Rat.cast_inv, Rat.cast_pow] using
      (Rat.cast_le (K := ℝ).mpr narrowSevenRowScaleCube_check)
  have hCubed : (center ^ (-(8 / 3 : ℝ))) ^ (3 : ℕ) ≤ (narrowSevenRowScaleUpper : ℝ) ^ (3 : ℕ) := by
    rw [hCube]
    exact hBound
  by_contra! h
  exact (not_lt_of_ge hCubed) (pow_lt_pow_left₀ h
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ narrowSevenRowScaleUpper)) (by decide : 3 ≠ 0))

private theorem narrowSevenRowRemainder_le (hMeas : Measurable angle)
    (hPos : ∀ᵐ z ∂μ, 0 < angle z) (raw : ℕ → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (hInverse : Integrable (fun z ↦ (Y angle z ^ (6 : ℕ))⁻¹) μ ∧
      (∫ z, (Y angle z ^ (6 : ℕ))⁻¹ ∂μ) ≤ (B : ℝ))
    (hSixteen : Integrable (fun z : Ω ↦ (1 - Y angle z) ^ (16 : ℕ)) μ ∧
      (∫ z : Ω, (1 - Y angle z) ^ (16 : ℕ) ∂μ) = (narrowSevenRowShiftedMoment raw 16 : ℝ)) :
    Integrable (fun z : Ω ↦ (1 - Y angle z) ^ (8 : ℕ) * (Y angle z ^ (3 : ℕ))⁻¹) μ ∧
    (∫ z : Ω, (1 - Y angle z) ^ (8 : ℕ) * (Y angle z ^ (3 : ℕ))⁻¹ ∂μ) ≤
      (sqrtUpper (narrowSevenRowShiftedMoment raw 16 * B) : ℝ) := by
  let f (z : Ω) := (1 - Y angle z) ^ (8 : ℕ)
  let g (z : Ω) := (Y angle z ^ (3 : ℕ))⁻¹
  have hf : Measurable f := (measurable_const.sub (measurable_Y hMeas)).pow_const _
  have hg : Measurable g := ((measurable_Y hMeas).pow_const _).inv
  have hGSq (z : Ω) : g z ^ 2 = (Y angle z ^ (6 : ℕ))⁻¹ := by
    unfold g
    rw [inv_pow, ← pow_mul]
  have hfLp : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show (8 : ℕ) * 2 = 16 by decide] using hSixteen.1
  have hgLp : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [hGSq] using hInverse.1
  have hfNN : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[μ] g := (Y_pos_ae hPos).mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hfNN hgNN (by simpa using hfLp) (by simpa using hgLp)
  have hC₀ : 0 ≤ (narrowSevenRowShiftedMoment raw 16 : ℝ) := by
    rw [← hSixteen.2]
    exact integral_nonneg (fun _ ↦ by positivity)
  have hQ : 0 ≤ narrowSevenRowShiftedMoment raw 16 * B :=
    mul_nonneg (by exact_mod_cast hC₀) hB
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, hGSq, f, ← pow_mul, show (8 : ℕ) * 2 = 16 by decide] at hHolder
  refine ⟨hfLp.integrable_mul hgLp, hHolder.trans ?_⟩
  rw [hSixteen.2, ← Real.sqrt_mul hC₀]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInverse.2 hC₀)).trans ?_
  simpa only [Rat.cast_mul] using sqrt_le_sqrtUpper hQ

/-- The rational shifted-envelope majorant using an upper bound for the unshifted
inverse sixth moment. -/
def narrowSevenRowAngularUpperOfInverseSix (B : ℚ) (raw : ℕ → ℚ) : ℚ :=
  narrowSevenRowScaleUpper *
    (((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * narrowSevenRowShiftedMoment raw j).sum +
      (5 / 2 : ℚ) * sqrtUpper (narrowSevenRowShiftedMoment raw 16 * (narrowSevenRowTaylorCenter ^ (6 : ℕ) * B)) +
      100 * narrowSevenRowShiftedMoment raw 8)

/-- A positive measurable angle with known raw moments and an inverse-sixth
bound admits the checked order-eight shifted envelope. -/
theorem narrowSevenRowAngle_inverse_le_of_raw_moments (hMeas : Measurable angle)
    (hPos : ∀ᵐ z ∂μ, 0 < angle z) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z, ENNReal.ofReal (angle z ^ j) ∂μ) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) (B : ℚ) (hB : 0 ≤ B)
    (hInv : (∫⁻ z, ENNReal.ofReal ((angle z ^ (6 : ℕ))⁻¹) ∂μ) ≤ ENNReal.ofReal (B : ℝ)) :
    (∫⁻ z, ENNReal.ofReal (angle z ^ (-(8 / 3 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (narrowSevenRowAngularUpperOfInverseSix B raw : ℝ) := by
  let U : ℚ := ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * narrowSevenRowShiftedMoment raw j).sum +
    (5 / 2 : ℚ) * sqrtUpper (narrowSevenRowShiftedMoment raw 16 * (narrowSevenRowTaylorCenter ^ (6 : ℕ) * B)) +
    100 * narrowSevenRowShiftedMoment raw 8
  let f (z : Ω) := (1 - Y angle z) ^ (8 : ℕ)
  let r (z : Ω) := f z * (Y angle z ^ (3 : ℕ))⁻¹
  let T (z : Ω) := narrowSevenRowInverseTaylor (Y angle z)
  let F (z : Ω) := T z + (5 / 2 : ℝ) * r z + 100 * f z
  have hShift := narrowSevenRowShiftedMoment_eq_integral hMeas hPos raw hRaw hRaw₀
  have hR := narrowSevenRowRemainder_le hMeas hPos raw
    (mul_nonneg (pow_nonneg (by norm_num [narrowSevenRowTaylorCenter]) _) hB)
    (narrowSevenRowShiftedInverseSix hMeas B hB hInv) (hShift 16 (by decide))
  have hTerm (j : ℕ) (hj : j ∈ Finset.range 8) :
      Integrable (fun z : Ω ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - Y angle z) ^ j) μ :=
    (hShift j (by have := Finset.mem_range.mp hj; omega)).1.const_mul _
  have hT : Integrable T μ := integrable_finsetSum _ hTerm
  have hTInt : (∫ z, T z ∂μ) =
      ∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * narrowSevenRowShiftedMoment raw j := by
    unfold T narrowSevenRowInverseTaylor
    rw [integral_finsetSum _ hTerm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, (hShift j (by have := Finset.mem_range.mp hj; omega)).2]
  have hf : Integrable f μ := (hShift 8 (by decide)).1
  have hr : Integrable r μ := hR.1
  have hSum : Integrable (fun z ↦ T z + (5 / 2 : ℝ) * r z) μ := hT.add (hr.const_mul _)
  have hF : Integrable F μ := hSum.add (hf.const_mul _)
  have hLe : ∀ᵐ z ∂μ, Y angle z ^ (-(8 / 3 : ℝ)) ≤ F z := by
    filter_upwards [Y_pos_ae hPos] with z hz
    refine (inverse_eightThird_le_taylor_eight_narrow hz).trans_eq ?_
    unfold F T r f
    ring
  have hNN : ∀ᵐ z ∂μ, 0 ≤ Y angle z ^ (-(8 / 3 : ℝ)) := (Y_pos_ae hPos).mono fun _ hz ↦ Real.rpow_nonneg hz.le _
  have hInt : Integrable (fun z ↦ Y angle z ^ (-(8 / 3 : ℝ))) μ :=
    hF.mono_nonneg ((measurable_Y hMeas).pow_const _).aestronglyMeasurable hNN hLe
  have hUpper : (∫⁻ z, ENNReal.ofReal (Y angle z ^ (-(8 / 3 : ℝ))) ∂μ) ≤ ENNReal.ofReal (U : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono_ae hInt hF hLe).trans ?_
    unfold F U
    rw [integral_add hSum (hf.const_mul (100 : ℝ)), integral_add hT (hr.const_mul (5 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, hTInt,
      show (∫ z, f z ∂μ) = (narrowSevenRowShiftedMoment raw 8 : ℝ) from (hShift 8 (by decide)).2,
      Rat.cast_add, Rat.cast_add, Rat.cast_list_sum, List.map_map,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR.2 (by norm_num))) le_rfl
  have hEq : ∀ᵐ z : Ω ∂μ, ENNReal.ofReal (angle z ^ (-(8 / 3 : ℝ))) =
      ENNReal.ofReal (center ^ (-(8 / 3 : ℝ))) * ENNReal.ofReal (Y angle z ^ (-(8 / 3 : ℝ))) := by
    filter_upwards [Y_pos_ae hPos] with z hz
    have hA : center * Y angle z = angle z := by unfold Y; field_simp [center_pos.ne']
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg center_pos.le _),
      ← Real.mul_rpow center_pos.le hz.le, hA]
  rw [lintegral_congr_ae hEq, lintegral_const_mul _ ((measurable_Y hMeas).pow_const _).ennreal_ofReal]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal narrowSevenRowScale_le) hUpper).trans_eq ?_
  change ENNReal.ofReal (narrowSevenRowScaleUpper : ℝ) * ENNReal.ofReal (U : ℝ) =
    ENNReal.ofReal ((narrowSevenRowScaleUpper * U : ℚ) : ℝ)
  rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ narrowSevenRowScaleUpper))]


private abbrev Draw := DimerSpectralSample 7 7 14 2 7

/-- The order-eight polynomial certificate, the inverse sixth moment
and exact raw moments through degree sixteen bound the original angle. -/
theorem narrowSevenRowAngle_inverse_le_of_table (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : Draw, ENNReal.ofReal (dimerSpectralAngle z ^ j) ∂dimerSpectralLaw 7 7 14 2 7) =
        ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) :
    (∫⁻ z : Draw, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂dimerSpectralLaw 7 7 14 2 7) ≤
      ENNReal.ofReal (narrowSevenRowAngularUpper raw : ℝ) := by
  have hI := sevenRowDimerAngle_inverse_nat_le (by decide : 6 < 14) (by decide : 6 < 49)
  have hPos := sevenRowDimerAngle_pos_ae (by decide : 0 < 14)
  have hNN : ∀ᵐ z : Draw ∂dimerSpectralLaw 7 7 14 2 7, 0 ≤ (dimerSpectralAngle z ^ (6 : ℕ))⁻¹ :=
    hPos.mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  refine narrowSevenRowAngle_inverse_le_of_raw_moments measurable_dimerSpectralAngle hPos raw hRaw hRaw₀
    (sevenRowDimerInverseQ 14 6) (by decide +kernel) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hNN]
  exact ENNReal.ofReal_le_ofReal hI.2

#print axioms narrowSevenRowAngle_inverse_le_of_raw_moments
#print axioms narrowSevenRowAngle_inverse_le_of_table

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
