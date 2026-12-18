import PEPSProofs.CheckerboardSevenDimerEndpoints

/-! The three remaining no-gift dimer endpoints at bond dimension seven.
A shifted polynomial and the exact angular moments through order twenty-four
suffice for the least concentrated dimer blocks. -/

open Finset MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenDimerCertificate

open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)

private def inverseTaylorTwelve (s : ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (inverseTaylorCoeff s j : ℝ) * (1 - x) ^ j

private def taylorComparisonTwelve (x : ℝ) : ℝ :=
  (1701 / 1000 : ℝ) * x ^ (-(3 : ℝ)) - x ^ (-(8 / 3 : ℝ))

private theorem taylorComparisonTwelve_contDiffAt {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ContDiffAt ℝ k taylorComparisonTwelve x :=
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).sub
    (Real.contDiffAt_rpow_const_of_ne hx.ne')

private theorem iterated_taylorComparisonTwelve {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k taylorComparisonTwelve x =
      (1701 / 1000 : ℝ) * ((∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) * x ^ (-(3 : ℝ) - (k : ℝ))) -
        ((∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) * x ^ (-(8 / 3 : ℝ) - (k : ℝ))) := by
  have h3 : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(3 : ℝ))) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hq : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  change iteratedDeriv k ((fun t : ℝ ↦ (1701 / 1000 : ℝ) * t ^ (-(3 : ℝ))) -
    fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x = _
  rw [iteratedDeriv_sub (contDiffAt_const.mul h3) hq, iteratedDeriv_const_mul _ h3,
    iterated_rpow, iterated_rpow]

private theorem iterated_twelve_taylorComparisonTwelve_nonneg {x : ℝ} (hx : 0 < x) (h24 : x ≤ 24) :
    0 ≤ iteratedDeriv 12 taylorComparisonTwelve x := by
  rw [iterated_taylorComparisonTwelve hx]
  have hpow : x ^ (-(8 / 3 : ℝ) - (12 : ℕ)) = x ^ (-(3 : ℝ) - (12 : ℕ)) * x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  rw [hpow]
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_ofNat, Nat.cast_zero]
  have hp : 0 ≤ x ^ (-(3 : ℝ) - (12 : ℕ)) := by positivity
  have hRoot : x ^ (1 / 3 : ℝ) ≤ 3 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos hx.le (by norm_num) (by norm_num)]
    exact h24.trans (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hRoot hp
  have hb : 0 ≤ x ^ (-(3 : ℝ) - (12 : ℕ)) * x ^ (1 / 3 : ℝ) := by positivity
  linarith

private theorem taylorComparisonTwelve_polynomial {x : ℝ} (hx : x ≠ 1) :
    taylorWithinEval taylorComparisonTwelve 11 (Set.uIcc 1 x) 1 x =
      (1701 / 1000 : ℝ) * inverseTaylorTwelve 3 x - inverseTaylorTwelve (8 / 3) x := by
  have hUD : UniqueDiffOn ℝ (Set.uIcc 1 x) := by
    rcases lt_or_gt_of_ne hx with h | h
    · simpa only [Set.uIcc_of_ge h.le] using uniqueDiffOn_Icc h
    · simpa only [Set.uIcc_of_le h.le] using uniqueDiffOn_Icc h
  have hCenter : (1 : ℝ) ∈ Set.uIcc 1 x := Set.left_mem_uIcc
  have hDeriv (k : ℕ) : iteratedDerivWithin k taylorComparisonTwelve (Set.uIcc 1 x) 1 =
      (1701 / 1000 : ℝ) * (∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) -
        (∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD (taylorComparisonTwelve_contDiffAt zero_lt_one k) hCenter,
      iterated_taylorComparisonTwelve zero_lt_one]
    simp
  rw [taylor_within_apply]
  simp_rw [hDeriv, smul_eq_mul]
  unfold inverseTaylorTwelve
  norm_num [inverseTaylorCoeff, Finset.sum_range_succ, Finset.prod_range_succ, List.range,
    List.range.loop, Nat.factorial]
  ring

private theorem inverse_cube_remainder_twelve {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ)) - inverseTaylorTwelve 3 x =
      (1 - x) ^ 12 * ((x ^ 3)⁻¹ + 12 * (x ^ 2)⁻¹ + 78 * x⁻¹) := by
  rw [Real.rpow_neg hx.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num [inverseTaylorTwelve, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  field_simp [hx.ne']
  ring

/-- A degree-eleven Taylor polynomial controls the inverse power of the
angular overlap. Comparing the twelfth derivatives gives a one-sided
remainder with the three exact inverse-cube coefficients. -/
theorem inverse_eightThird_le_taylor_twelve_on {x : ℝ} (hx : 0 < x) (h24 : x ≤ 24) :
    x ^ (-(8 / 3 : ℝ)) ≤ (∑ j ∈ Finset.range 12, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - x) ^ j) +
      (1701 / 1000 : ℝ) * ((1 - x) ^ 12 * ((x ^ 3)⁻¹ + 12 * (x ^ 2)⁻¹ + 78 * x⁻¹)) := by
  change _ ≤ inverseTaylorTwelve (8 / 3) x + _
  by_cases h : x = 1
  · subst x
    norm_num [inverseTaylorTwelve, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  have hSubset : Set.uIcc 1 x ⊆ Set.Icc (min 1 x) (24 : ℝ) :=
    Set.uIcc_subset_Icc ⟨min_le_left _ _, by norm_num⟩ ⟨min_le_right _ _, h24⟩
  have hSmooth : ContDiffOn ℝ (↑(11 : ℕ) + 1) taylorComparisonTwelve (Set.uIcc 1 x) := by
    intro t ht
    have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset ht).1
    exact (taylorComparisonTwelve_contDiffAt ht' 12).contDiffWithinAt
  obtain ⟨t, ht, hRest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm h) hSmooth
  have htClosed : t ∈ Set.uIcc 1 x := ⟨ht.1.le, ht.2.le⟩
  have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset htClosed).1
  have hDeriv := iterated_twelve_taylorComparisonTwelve_nonneg ht' (hSubset htClosed).2
  have hNN : 0 ≤ taylorComparisonTwelve x - taylorWithinEval taylorComparisonTwelve 11 (Set.uIcc 1 x) 1 x := by
    rw [hRest]
    change 0 ≤ iteratedDeriv 12 taylorComparisonTwelve t * (x - 1) ^ (12 : ℕ) / _
    exact div_nonneg (mul_nonneg hDeriv (by positivity)) (by positivity)
  rw [taylorComparisonTwelve_polynomial h] at hNN
  unfold taylorComparisonTwelve at hNN
  rw [← inverse_cube_remainder_twelve hx]
  linarith

theorem inverse_eightThird_le_taylor_twelve {x : ℝ} (hx : 0 < x) (h7 : x ≤ 7) :
    x ^ (-(8 / 3 : ℝ)) ≤ inverseTaylorTwelve (8 / 3) x +
      (1701 / 1000 : ℝ) * ((1 - x) ^ 12 * ((x ^ 3)⁻¹ + 12 * (x ^ 2)⁻¹ + 78 * x⁻¹)) := by
  exact inverse_eightThird_le_taylor_twelve_on hx (h7.trans (by norm_num))

private def shiftedAngle {a b : ℕ} (c : ℚ) (z : DimerSample a b) : ℝ :=
  dimerAngle z / (c : ℝ)

private theorem shiftedAngle_measurable {a b : ℕ} (c : ℚ) :
    Measurable (shiftedAngle (a := a) (b := b) c) :=
  angle_measurable.div_const _

private def shiftedMoment (a b : ℕ) (c : ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (Nat.choose k j : ℚ) * (-7 / c) ^ j * angularMoment a b j).sum

/-- Shifting and rescaling the Schur moments gives the exact centered
powers about any rational center. -/
theorem shiftedMoment_eq_integral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (c : ℚ) (k : ℕ) :
    Integrable (fun z : DimerSample a b ↦ (1 - shiftedAngle c z) ^ k) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (1 - shiftedAngle c z) ^ k ∂dimerLaw a b) = (shiftedMoment a b c k : ℝ) := by
  let f (j : ℕ) (z : DimerSample a b) :=
    (Nat.choose k j : ℝ) * (-7 / (c : ℝ)) ^ j * (dimerAngle z / 7) ^ j
  have hInt (j : ℕ) : Integrable (f j) (dimerLaw a b) :=
    (dimerAngle_positive_integral ha hb j).1.const_mul _
  have hEq (j : ℕ) : (∫ z, f j z ∂dimerLaw a b) =
      (Nat.choose k j : ℝ) * (-7 / (c : ℝ)) ^ j * angularMoment a b j := by
    unfold f
    rw [integral_const_mul, (dimerAngle_positive_integral ha hb j).2]
  have hBin (z : DimerSample a b) : (1 - shiftedAngle c z) ^ k =
      ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - shiftedAngle c z = (-7 / (c : ℝ)) * (dimerAngle z / 7) + 1 by
      unfold shiftedAngle
      ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ fun j _ ↦ hInt j, ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
  simp_rw [hEq]
  unfold shiftedMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_neg, Rat.cast_ofNat]

private def shiftedTailTerm (a b : ℕ) (c : ℚ) (k : ℕ) : ℚ :=
  sqrtUpper (shiftedMoment a b c 24 * betaUpper b (2 * k))

private theorem shiftedRemainder_le {a b k : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (c : ℚ) (hk : 2 * k < b) :
    Integrable (fun z : DimerSample a b ↦ (1 - shiftedAngle c z) ^ 12 * (dimerAngle z ^ k)⁻¹)
      (dimerLaw a b) ∧
    (∫ z : DimerSample a b, (1 - shiftedAngle c z) ^ 12 * (dimerAngle z ^ k)⁻¹ ∂dimerLaw a b) ≤
      (shiftedTailTerm a b c k : ℝ) := by
  let f (z : DimerSample a b) := (1 - shiftedAngle c z) ^ (12 : ℕ)
  let g (z : DimerSample a b) := (dimerAngle z ^ k)⁻¹
  have hf : Measurable f := (measurable_const.sub (shiftedAngle_measurable c)).pow_const _
  have hg : Measurable g := (angle_measurable.pow_const _).inv
  have hfLp : MemLp f 2 (dimerLaw a b) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show 12 * 2 = 24 by decide] using (shiftedMoment_eq_integral ha hb c 24).1
  have hInv := angle_inverse_nat_le (a := a) (by omega : 0 < a) hk
  have hgLp : MemLp g 2 (dimerLaw a b) := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [g, ← inv_pow, ← pow_mul, Nat.mul_comm k 2] using hInv.1
  have hNN : 0 ≤ᵐ[dimerLaw a b] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[dimerLaw a b] g :=
    (angle_ae_pos (by omega) (by omega)).mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNN hgNN
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [f, g, Real.rpow_ofNat, ← pow_mul, show (12 : ℕ) * 2 = 24 by decide,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound
  have hC := (shiftedMoment_eq_integral ha hb c 24).2
  have hC0 : 0 ≤ (shiftedMoment a b c 24 : ℝ) := by
    rw [← hC]
    exact integral_nonneg fun _ ↦ by positivity
  have hCQ : 0 ≤ shiftedMoment a b c 24 := by exact_mod_cast hC0
  refine ⟨hfLp.integrable_mul hgLp, hBound.trans ?_⟩
  rw [hC, ← Real.sqrt_mul hC0]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv.2 hC0)).trans ?_
  simpa only [Rat.cast_mul, shiftedTailTerm] using
    sqrt_le_sqrtUpper (mul_nonneg hCQ (betaUpper_nonneg b (2 * k)))

private def shiftedPolynomial (a b : ℕ) (c : ℚ) : ℚ :=
  ((List.range 12).map fun j ↦ inverseTaylorCoeff (8 / 3) j * shiftedMoment a b c j).sum

private theorem shiftedPolynomial_integral {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) (c : ℚ) :
    Integrable (fun z : DimerSample a b ↦ inverseTaylorTwelve (8 / 3) (shiftedAngle c z)) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, inverseTaylorTwelve (8 / 3) (shiftedAngle c z) ∂dimerLaw a b) =
        (shiftedPolynomial a b c : ℝ) := by
  have hInt (j : ℕ) (_ : j ∈ Finset.range 12) :
      Integrable (fun z : DimerSample a b ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - shiftedAngle c z) ^ j)
        (dimerLaw a b) := (shiftedMoment_eq_integral ha hb c j).1.const_mul _
  unfold inverseTaylorTwelve
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, shiftedPolynomial, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (shiftedMoment_eq_integral ha hb c j).2]
  simp only [Function.comp_apply, Rat.cast_mul]

private def shiftedAngularUpper (a b : ℕ) (c : ℚ) : ℚ :=
  shiftedPolynomial a b c + 1701 / 1000 *
    (c ^ 3 * shiftedTailTerm a b c 3 + 12 * c ^ 2 * shiftedTailTerm a b c 2 + 78 * c * shiftedTailTerm a b c 1)


private theorem shiftedAngular_inverse_le {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b) {c : ℚ} (hc : 1 ≤ c) :
    Integrable (fun z : DimerSample a b ↦ shiftedAngle c z ^ (-(8 / 3 : ℝ))) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, shiftedAngle c z ^ (-(8 / 3 : ℝ)) ∂dimerLaw a b) ≤
        (shiftedAngularUpper a b c : ℝ) := by
  let μ := dimerLaw a b
  let X (z : DimerSample a b) := dimerAngle z
  let Y (z : DimerSample a b) := shiftedAngle c z
  let T (z : DimerSample a b) := inverseTaylorTwelve (8 / 3) (Y z)
  let r (k : ℕ) (z : DimerSample a b) := (1 - Y z) ^ 12 * (X z ^ k)⁻¹
  let R (z : DimerSample a b) := (c : ℝ) ^ 3 * r 3 z + 12 * (c : ℝ) ^ 2 * r 2 z + 78 * (c : ℝ) * r 1 z
  let f (z : DimerSample a b) := Y z ^ (-(8 / 3 : ℝ))
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc₀ : 0 < (c : ℝ) := zero_lt_one.trans_le hc'
  have hX := angle_ae_pos (a := a) (b := b) (by omega) (by omega)
  have hY : ∀ᵐ z ∂μ, 0 < Y z := hX.mono fun _ hz ↦ div_pos hz hc₀
  have hT := shiftedPolynomial_integral ha hb c
  have h₁ := shiftedRemainder_le ha hb c (k := 1) (by omega)
  have h₂ := shiftedRemainder_le ha hb c (k := 2) (by omega)
  have h₃ := shiftedRemainder_le ha hb c (k := 3) (by omega)
  have hI₃ : Integrable (fun z ↦ (c : ℝ) ^ 3 * r 3 z) μ := h₃.1.const_mul _
  have hI₂ : Integrable (fun z ↦ 12 * (c : ℝ) ^ 2 * r 2 z) μ := h₂.1.const_mul _
  have hI₁ : Integrable (fun z ↦ 78 * (c : ℝ) * r 1 z) μ := h₁.1.const_mul _
  have hI₃₂ : Integrable (fun z ↦ (c : ℝ) ^ 3 * r 3 z + 12 * (c : ℝ) ^ 2 * r 2 z) μ := hI₃.add hI₂
  have hR : Integrable R μ := hI₃₂.add hI₁
  have hRest : Integrable (fun z ↦ T z + 1701 / 1000 * R z) μ := hT.1.add (hR.const_mul _)
  have hf : Measurable f := (shiftedAngle_measurable c).pow_const _
  have hf0 : 0 ≤ᵐ[μ] f := hY.mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hBound : ∀ᵐ z ∂μ, f z ≤ T z + 1701 / 1000 * R z := by
    filter_upwards [hX, hY] with z hx hy
    have h7 : Y z ≤ 7 := (div_le_self hx.le hc').trans (angle_le_seven z)
    have h := inverse_eightThird_le_taylor_twelve hy h7
    have hScale (k : ℕ) : (Y z ^ k)⁻¹ = (c : ℝ) ^ k * (X z ^ k)⁻¹ := by
      change ((X z / (c : ℝ)) ^ k)⁻¹ = _
      rw [div_pow, inv_div, div_eq_mul_inv]
    have hScaleOne : (Y z)⁻¹ = (c : ℝ) * (X z)⁻¹ := by
      simpa only [pow_one] using hScale 1
    rw [hScale 3, hScale 2, hScaleOne] at h
    convert h using 1
    unfold R r
    simp only [pow_one]
    ring
  have hfInt : Integrable f μ := hRest.mono' hf.aestronglyMeasurable (by
    filter_upwards [hf0, hBound] with z hNN hle
    rwa [Real.norm_of_nonneg hNN])
  refine ⟨hfInt, ?_⟩
  calc
    _ ≤ ∫ z, T z + 1701 / 1000 * R z ∂μ := integral_mono_ae hfInt hRest hBound
    _ = (shiftedPolynomial a b c : ℝ) +
        (1701 / 1000 : ℝ) * ((c : ℝ) ^ 3 * (∫ z, r 3 z ∂μ) +
          12 * (c : ℝ) ^ 2 * (∫ z, r 2 z ∂μ) + 78 * (c : ℝ) * ∫ z, r 1 z ∂μ) := by
      rw [integral_add hT.1 (hR.const_mul _), integral_const_mul, hT.2]
      unfold R
      rw [integral_add hI₃₂ hI₁, integral_add hI₃ hI₂, integral_const_mul,
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      simp only [shiftedAngularUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      gcongr
      · exact h₃.2
      · exact h₂.2
      · exact h₁.2

private def smallDimerCenter (i j : Fin 3) : ℚ :=
  if i.val + j.val = 0 then 9 / 8 else 41 / 40

private theorem one_le_smallDimerCenter (i j : Fin 3) : 1 ≤ smallDimerCenter i j := by
  unfold smallDimerCenter
  split <;> norm_num

set_option maxHeartbeats 0 in
private theorem small_radial_angular_cubes_checked (i j : Fin 3) (h : i.val + j.val < 2) :
    let b := dimerBlock i j
    let c := smallDimerCenter i j
    radialMajorantQ (b.rows * 7) * radialMajorantQ (b.columns * 7) *
      ((shiftedAngularUpper b.rows b.columns c) ^ 3 / c ^ 8) ≤
        checkerboardSevenInverseEndpoint b 0 ^ 3 := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ _ + _ < 2) h) | decide +kernel


/-- The remaining three no-gift dimer rows, using the shifted angular
moments and the same radial inverse moment as the other six rows. -/
theorem small_gaussianDimer_noGifts_endpoint (i j : Fin 3) (h : i.val + j.val < 2) :
    let b := dimerBlock i j
    (∫⁻ z : DimerSample b.rows b.columns,
      ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw b.rows b.columns) ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b 0 : ℝ) := by
  dsimp only
  let b := dimerBlock i j
  let a := b.rows
  let m := b.columns
  let c := smallDimerCenter i j
  let p : ℝ := checkerboardSevenInverseEndpoint b 0
  let U : ℝ := shiftedAngularUpper a m c
  let A : ℝ := (c : ℝ) ^ (-(8 / 3 : ℝ)) * U
  change (∫⁻ z : DimerSample a m, ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
    ∂dimerLaw a m) ≤ ENNReal.ofReal p
  have ha : 7 ≤ a := by
    fin_cases i <;> norm_num [a, b, dimerBlock, CheckerboardSevenBlock.rows,
      CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.firstEarlier]
  have hm : 7 ≤ m := by
    fin_cases j <;> norm_num [m, b, dimerBlock, CheckerboardSevenBlock.columns,
      CheckerboardSevenBlock.internalEdge, CheckerboardSevenBlock.whiteEarlier]
  have har : (14 : ℝ) ≤ ((a * 7 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ a * 7 by omega)
  have hmr : (14 : ℝ) ≤ ((m * 7 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ m * 7 by omega)
  have hc : 1 ≤ c := one_le_smallDimerCenter i j
  have hc₀ : (0 : ℝ) < c := by exact_mod_cast zero_lt_one.trans_le hc
  have hS := shiftedAngular_inverse_le ha hm hc
  have hAnglePos := angle_ae_pos (a := a) (b := m) (by omega) (by omega)
  have hNN : 0 ≤ᵐ[dimerLaw a m] fun z : DimerSample a m ↦ shiftedAngle c z ^ (-(8 / 3 : ℝ)) :=
    hAnglePos.mono fun _ hz ↦ Real.rpow_nonneg (div_nonneg hz.le hc₀.le) _
  have hU0 : 0 ≤ U := (integral_nonneg_of_ae hNN).trans hS.2
  have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hc₀.le _) hU0
  have hAngle : (∫⁻ z : DimerSample a m, ENNReal.ofReal (dimerAngle z ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw a m) ≤ ENNReal.ofReal A := by
    have hEq : (fun z : DimerSample a m ↦ ENNReal.ofReal (dimerAngle z ^ (-(8 / 3 : ℝ)))) =ᵐ[dimerLaw a m]
        fun z ↦ ENNReal.ofReal ((c : ℝ) ^ (-(8 / 3 : ℝ))) *
          ENNReal.ofReal (shiftedAngle c z ^ (-(8 / 3 : ℝ))) := by
      filter_upwards [hAnglePos] with z hz
      have hScale : (c : ℝ) * (dimerAngle z / (c : ℝ)) = dimerAngle z := by
        calc
          _ = ((c : ℝ) / (c : ℝ)) * dimerAngle z := by ring
          _ = _ := by rw [div_self hc₀.ne', one_mul]
      unfold shiftedAngle
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc₀.le _),
        ← Real.mul_rpow hc₀.le (div_nonneg hz.le hc₀.le), hScale]
    rw [lintegral_congr_ae hEq,
      lintegral_const_mul _ ((shiftedAngle_measurable c).pow_const _).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hS.1 hNN, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₀.le _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS.2 (Real.rpow_nonneg hc₀.le _))
  have hp : 0 ≤ p := by unfold p checkerboardSevenInverseEndpoint; positivity
  let R (n : ℕ) := checkerboardSevenRadialMoment n (8 / 3)
  have hR {n : ℕ} (hn : (14 : ℝ) ≤ n) : 0 ≤ R n := by
    have hn' : 0 < (n : ℝ) := by linarith
    have hShape : 0 < (n : ℝ) - 8 / 3 := by linarith
    unfold R checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos hn', Real.Gamma_pos_of_pos hShape]
  have hRa := hR har
  have hRm := hR hmr
  have hCubes := small_radial_angular_cubes_checked i j h
  have hCubeA : A ^ 3 = U ^ 3 / (c : ℝ) ^ 8 := by
    have hPow : ((c : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) = (c : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
      norm_num [Real.rpow_natCast]
    unfold A
    rw [mul_pow, Real.rpow_neg hc₀.le, inv_pow, hPow, inv_mul_eq_div]
  have hQ : checkerboardSevenRadialMajorant (a * 7 : ℕ) *
      checkerboardSevenRadialMajorant (m * 7 : ℕ) * A ^ 3 ≤ p ^ 3 := by
    rw [hCubeA]
    have hQ := show (radialMajorantQ (a * 7) * radialMajorantQ (m * 7) *
        ((shiftedAngularUpper a m c) ^ 3 / c ^ 8) : ℝ) ≤
        ((checkerboardSevenInverseEndpoint b 0 : ℚ) : ℝ) ^ 3 by exact_mod_cast hCubes
    simpa only [Rat.cast_mul, Rat.cast_div, radialMajorantQ_cast, Rat.cast_pow] using hQ
  have hMoment : R (a * 7) * R (m * 7) * A ≤ p := by
    have h3 : (R (a * 7) * R (m * 7) * A) ^ 3 ≤ p ^ 3 := by
      rw [mul_pow, mul_pow]
      refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hA0 _)).trans hQ
      exact mul_le_mul (checkerboardSeven_radial_cube_le_majorant har)
        (checkerboardSeven_radial_cube_le_majorant hmr) (pow_nonneg hRm _)
        ((pow_nonneg hRa _).trans (checkerboardSeven_radial_cube_le_majorant har))
    by_contra! hlt
    exact (not_lt_of_ge h3) (pow_lt_pow_left₀ hlt hp (by decide : 3 ≠ 0))
  have hF := checkerboardSeven_dimer_inverse_factor (D := 7) (a := a) (b := m) (by decide)
    (by linarith : (8 / 3 : ℝ) < ↑(a * 7)) (by linarith : (8 / 3 : ℝ) < ↑(m * 7))
  rw [hF]
  change ENNReal.ofReal (R (a * 7)) * ENNReal.ofReal (R (m * 7)) *
      (∫⁻ z : DimerSample a m, ENNReal.ofReal (dimerAngle z ^ (-(8 / 3 : ℝ))) ∂dimerLaw a m) ≤ _
  refine (mul_le_mul' le_rfl hAngle).trans ?_
  rw [← ENNReal.ofReal_mul hRa, ← ENNReal.ofReal_mul (mul_nonneg hRa hRm)]
  exact ENNReal.ofReal_le_ofReal hMoment

/-- All nine dimension-seven block shapes satisfy their no-gift dimer
endpoints under the original independent complex Gaussian law. -/
theorem all_gaussianDimer_noGifts_endpoints (i j : Fin 3) :
    let b := dimerBlock i j
    (∫⁻ z : DimerSample b.rows b.columns,
      ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂dimerLaw b.rows b.columns) ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b 0 : ℝ) := by
  by_cases h : 2 ≤ i.val + j.val
  · exact gaussianDimer_noGifts_endpoint i j h
  · exact small_gaussianDimer_noGifts_endpoint i j (lt_of_not_ge h)

end PEPSProofs.ReadoutBorn.SevenDimerCertificate
