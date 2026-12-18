import PEPSProofs.CheckerboardSevenGiftDimerAverage
import PEPSProofs.CheckerboardSevenDimerSmallEndpoints

/-! The one-donation dimer with 49 black rows and any white Gaussian
column count at least seven. Both radii are kept separate from the
normalized rank-fourteen angular variable. -/

open Finset Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff iterated_rpow radialMajorantQ radialMajorantQ_cast)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)

private theorem giftDimerCubeRoot_le {x : ℝ} (hx : 0 < x) (h14 : x ≤ 14) :
    x ^ (1 / 3 : ℝ) ≤ 5 / 2 := by
  by_contra! h
  have h3 := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 5 / 2) (by decide : 3 ≠ 0)
  have hPow : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [hPow] at h3
  norm_num at h3
  linarith

private def inverseTaylorEight (s : ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 8, (inverseTaylorCoeff s j : ℝ) * (1 - x) ^ j

private def taylorComparisonEight (c x : ℝ) : ℝ :=
  c * x ^ (-(3 : ℝ)) - x ^ (-(8 / 3 : ℝ))

private theorem taylorComparisonEight_contDiffAt (c : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ContDiffAt ℝ k (taylorComparisonEight c) x :=
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).sub
    (Real.contDiffAt_rpow_const_of_ne hx.ne')

private theorem iterated_taylorComparisonEight (c : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (taylorComparisonEight c) x =
      c * ((∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) * x ^ (-(3 : ℝ) - (k : ℝ))) -
        ((∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) * x ^ (-(8 / 3 : ℝ) - (k : ℝ))) := by
  have h3 : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(3 : ℝ))) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hq : ContDiffAt ℝ ↑k (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  change iteratedDeriv k ((fun t : ℝ ↦ c * t ^ (-(3 : ℝ))) -
    fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) x = _
  rw [iteratedDeriv_sub (contDiffAt_const.mul h3) hq, iteratedDeriv_const_mul _ h3,
    iterated_rpow, iterated_rpow]

private theorem iterated_eight_taylorComparisonEight_nonneg {x c : ℝ} (hx : 0 < x)
    (hc : (1621477 / 2657205 : ℝ) * x ^ (1 / 3 : ℝ) ≤ c) :
    0 ≤ iteratedDeriv 8 (taylorComparisonEight c) x := by
  rw [iterated_taylorComparisonEight c hx]
  have hpow : x ^ (-(8 / 3 : ℝ) - (8 : ℕ)) = x ^ (-(3 : ℝ) - (8 : ℕ)) * x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    norm_num
  rw [hpow]
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_ofNat, Nat.cast_zero]
  have hp : 0 ≤ x ^ (-(3 : ℝ) - (8 : ℕ)) := by positivity
  have h := mul_le_mul_of_nonneg_right hc hp
  linarith

private theorem taylorComparisonEight_polynomial (c : ℝ) {x : ℝ} (hx : x ≠ 1) :
    taylorWithinEval (taylorComparisonEight c) 7 (Set.uIcc 1 x) 1 x =
      c * inverseTaylorEight 3 x - inverseTaylorEight (8 / 3) x := by
  have hUD : UniqueDiffOn ℝ (Set.uIcc 1 x) := by
    rcases lt_or_gt_of_ne hx with h | h
    · simpa only [Set.uIcc_of_ge h.le] using uniqueDiffOn_Icc h
    · simpa only [Set.uIcc_of_le h.le] using uniqueDiffOn_Icc h
  have hCenter : (1 : ℝ) ∈ Set.uIcc 1 x := Set.left_mem_uIcc
  have hDeriv (k : ℕ) : iteratedDerivWithin k (taylorComparisonEight c) (Set.uIcc 1 x) 1 =
      c * (∏ j ∈ Finset.range k, (-(3 : ℝ) - j)) -
        (∏ j ∈ Finset.range k, (-(8 / 3 : ℝ) - j)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD (taylorComparisonEight_contDiffAt c zero_lt_one k) hCenter,
      iterated_taylorComparisonEight c zero_lt_one]
    simp
  rw [taylor_within_apply]
  simp_rw [hDeriv, smul_eq_mul]
  unfold inverseTaylorEight
  norm_num [inverseTaylorCoeff, Finset.sum_range_succ, Finset.prod_range_succ, List.range,
    List.range.loop, Nat.factorial]
  ring

private theorem inverse_cube_remainder_eight {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ)) - inverseTaylorEight 3 x =
      (1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹) := by
  rw [Real.rpow_neg hx.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num [inverseTaylorEight, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  field_simp [hx.ne']
  ring

/-- Compare the eighth derivatives on the interval between the Taylor
center and the evaluation point. The rational coefficient is the ratio
of the eighth rising products at eight-thirds and three. -/
theorem inverse_eightThird_le_taylor_eight_on {x M c : ℝ} (hx : 0 < x) (hM : 1 ≤ M) (hxM : x ≤ M)
    (hc : (1621477 / 2657205 : ℝ) * M ^ (1 / 3 : ℝ) ≤ c) :
    x ^ (-(8 / 3 : ℝ)) ≤ inverseTaylorEight (8 / 3) x +
      c * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)) := by
  by_cases h : x = 1
  · subst x
    norm_num [inverseTaylorEight, inverseTaylorCoeff, Finset.sum_range_succ, List.range, List.range.loop]
  have hSubset : Set.uIcc 1 x ⊆ Set.Icc (min 1 x) M :=
    Set.uIcc_subset_Icc ⟨min_le_left _ _, hM⟩ ⟨min_le_right _ _, hxM⟩
  have hSmooth : ContDiffOn ℝ (↑(7 : ℕ) + 1) (taylorComparisonEight c) (Set.uIcc 1 x) := by
    intro t ht
    have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset ht).1
    exact (taylorComparisonEight_contDiffAt c ht' 8).contDiffWithinAt
  obtain ⟨t, ht, hRest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm h) hSmooth
  have htClosed : t ∈ Set.uIcc 1 x := ⟨ht.1.le, ht.2.le⟩
  have ht' : 0 < t := (lt_min zero_lt_one hx).trans_le (hSubset htClosed).1
  have hRoot := Real.rpow_le_rpow ht'.le (hSubset htClosed).2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hCoeff := (mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 1621477 / 2657205)).trans hc
  have hDeriv := iterated_eight_taylorComparisonEight_nonneg ht' hCoeff
  have hNN : 0 ≤ taylorComparisonEight c x - taylorWithinEval (taylorComparisonEight c) 7 (Set.uIcc 1 x) 1 x := by
    rw [hRest]
    change 0 ≤ iteratedDeriv 8 (taylorComparisonEight c) t * (x - 1) ^ (8 : ℕ) / _
    exact div_nonneg (mul_nonneg hDeriv (by positivity)) (by positivity)
  rw [taylorComparisonEight_polynomial c h] at hNN
  unfold taylorComparisonEight at hNN
  rw [← inverse_cube_remainder_eight hx]
  linarith

/-- The original factor-two bound on a rank-fourteen angular variable. -/
theorem inverse_eightThird_le_taylor_eight {x : ℝ} (hx : 0 < x) (h14 : x ≤ 14) :
    x ^ (-(8 / 3 : ℝ)) ≤ inverseTaylorEight (8 / 3) x +
      (2 : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)) := by
  refine inverse_eightThird_le_taylor_eight_on hx (by norm_num) h14 ?_
  have hRoot := giftDimerCubeRoot_le (x := 14) (by norm_num) le_rfl
  exact (mul_le_mul_of_nonneg_left hRoot (by norm_num : (0 : ℝ) ≤ 1621477 / 2657205)).trans (by norm_num)

/-- Central moments about one, expressed using the uncentered table. -/
def singleGiftDimerCenteredMoment (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (Nat.choose k j : ℚ) * (-1) ^ j * raw j).sum

/-- The scaled beta bound (recipient row count 49 and compressed bond
dimension 14) for integer inverse moments of the angle. -/
def singleGiftDimerBeta (k : ℕ) : ℚ :=
  ((685 : ℕ).descFactorial k : ℚ) / (14 ^ k * ((48 : ℕ).descFactorial k : ℚ))

variable {b : ℕ}

private abbrev InternalDraw (b : ℕ) := Sample (Fin b × Fin 7)
private abbrev ReducedDonor := Sample (Fin 7 × Fin 2)
private abbrev ReducedRecipient := Sample (Fin 49 × (Fin 7 × Fin 2))
private abbrev DimerDraw (b : ℕ) := DimerSpectralSample 49 7 b 2 7
private abbrev dimerAngleLaw (b : ℕ) := dimerSpectralLaw 49 7 b 2 7
private abbrev dimerCovarianceLaw (b : ℕ) := (law (Fin b × Fin 7)).prod (law (Fin 7 × Fin 2))

private def jointSpectralDensity (z : InternalDraw b × ReducedDonor) :
    Matrix (Fin 7 × Fin 2) (Fin 7 × Fin 2) ℂ :=
  normalizedGaussianWishart z.1 ⊗ₖ normalizedGaussianWishart z.2

private theorem dimerProbeTrace_ae_pos {I : Type*} [Fintype I] [Nonempty I] {a : ℕ} (ha : 0 < a) :
    ∀ᵐ x : Sample (Fin a × I) ∂law (Fin a × I), 0 < (gaussianProbeMatrix x).trace.re := by
  let i : I := Classical.choice ‹Nonempty I›
  have hP := (measurePreserving_eval (fun _ : I ↦ law (Fin a)) i).comp
    (gaussianArrayColumns_measurePreserving a)
  have hX := hP.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos ha)
  filter_upwards [hX] with x hx
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  · exact div_pos hx (by exact_mod_cast ha)

private theorem normalizedDimerPSD {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ} (z : Sample (Fin a × I)) :
    (normalizedGaussianWishart z).PosSemidef := by
  have h := gaussianProbeMatrix_posSemidef z
  rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg

private theorem normalizedDimer_trace_one_ae {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {a : ℕ} (ha : 0 < a) :
    ∀ᵐ z : Sample (Fin a × I) ∂law (Fin a × I), (normalizedGaussianWishart z).trace = 1 := by
  filter_upwards [dimerProbeTrace_ae_pos (I := I) ha] with z hz
  have hIm := (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef z).trace_nonneg).2
  rw [normalizedGaussianWishart, Matrix.trace_smul]
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.one_re]
  · rw [Complex.real_smul, Complex.im_ofReal_mul, ← hIm, mul_zero, Complex.one_im]

private theorem jointSpectralDensity_posSemidef (z : InternalDraw b × ReducedDonor) :
    (jointSpectralDensity z).PosSemidef :=
  (normalizedDimerPSD z.1).kronecker (normalizedDimerPSD z.2)

private theorem jointSpectralDensity_trace_one_ae (hb : 0 < b) :
    ∀ᵐ z : InternalDraw b × ReducedDonor ∂(dimerCovarianceLaw b), (jointSpectralDensity z).trace = 1 := by
  have hw := normalizedDimer_trace_one_ae (I := Fin 7) hb
  have hd := normalizedDimer_trace_one_ae (I := Fin 2) (by decide : 0 < 7)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw, Measure.quasiMeasurePreserving_snd.ae hd] with z hw hd
  rw [jointSpectralDensity, Matrix.trace_kronecker, hw, hd, one_mul]

private theorem measurable_dimerProbeEntry {I : Type*} [Fintype I] {a : ℕ} (i j : I) :
    Measurable (fun x : Sample (Fin a × I) ↦ gaussianProbeMatrix x i j) := by
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
  fun_prop

private theorem measurable_dimerNormalizedEntry {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ} (i j : I) :
    Measurable (fun y : Sample (Fin a × I) ↦ normalizedGaussianWishart y i j) := by
  unfold normalizedGaussianWishart
  change Measurable (fun y : Sample (Fin a × I) ↦ ((gaussianProbeMatrix y).trace.re)⁻¹ • gaussianProbeMatrix y i j)
  have h := measurable_gaussianProbeTrace (p := a) (1 : Matrix I I ℂ)
  change Measurable (fun y : Sample (Fin a × I) ↦ gaussianProbeTrace 1 y) at h
  simp only [gaussianProbeTrace, Matrix.one_mul] at h
  exact h.inv.smul (measurable_dimerProbeEntry i j)

private theorem measurable_dimerProbe_joint {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {a : ℕ} {ρ : Ω → Matrix I I ℂ} (hρ : ∀ i j, Measurable (fun y ↦ ρ y i j)) :
    Measurable (fun z : Ω × Sample (Fin a × I) ↦ gaussianProbeTrace (ρ z.1) z.2) := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      ((hρ i j).comp measurable_fst).mul ((measurable_dimerProbeEntry j i).comp measurable_snd))

private theorem measurable_compressedDimerProbe :
    Measurable (fun z : DimerDraw b ↦ gaussianProbeTrace (jointSpectralDensity z.1) z.2) := by
  apply measurable_dimerProbe_joint
  intro i j
  change Measurable (fun y : InternalDraw b × ReducedDonor ↦
    normalizedGaussianWishart y.1 i.1 j.1 * normalizedGaussianWishart y.2 i.2 j.2)
  exact ((measurable_dimerNormalizedEntry i.1 j.1).comp measurable_fst).mul
    ((measurable_dimerNormalizedEntry i.2 j.2).comp measurable_snd)

private theorem measurable_certifiedDimerAngle : Measurable (dimerSpectralAngle : DimerDraw b → ℝ) :=
  (measurable_compressedDimerProbe.div ((measurable_gaussianProbeTrace 1).comp measurable_snd)).const_mul _

private theorem certifiedRecipientAngle_nonneg (ρ : Matrix (Fin 7 × Fin 2) (Fin 7 × Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (x : ReducedRecipient) : 0 ≤ recipientAngle ρ x := by
  unfold recipientAngle gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul]
  have hx := gaussianProbeMatrix_posSemidef x
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hx)).1 (Complex.nonneg_iff.mp hx.trace_nonneg).1)

private theorem certifiedDimerAngle_nonneg (z : DimerDraw b) : 0 ≤ dimerSpectralAngle z :=
  certifiedRecipientAngle_nonneg _ (jointSpectralDensity_posSemidef z.1) z.2

open scoped Matrix.Norms.L2Operator in
private theorem certifiedDimerAngle_pos_le_ae (hb : 0 < b) :
    ∀ᵐ z : DimerDraw b ∂(dimerAngleLaw b), 0 < dimerSpectralAngle z ∧ dimerSpectralAngle z ≤ 14 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_certifiedDimerAngle).inter
    (measurableSet_le measurable_certifiedDimerAngle measurable_const))).mpr
  filter_upwards [jointSpectralDensity_trace_one_ae hb] with y hy
  let τ := jointSpectralDensity y
  have hτ := jointSpectralDensity_posSemidef y
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 49) τ hτ hy,
    dimerProbeTrace_ae_pos (I := Fin 7 × Fin 2) (by decide : 0 < 49)] with x hx hTr
  let B := gaussianProbeMatrix x
  have hB := gaussianProbeMatrix_posSemidef x
  have hNorm : ‖τ‖ ≤ 1 := hτ.l2_opNorm_le_trace_re.trans (by simp [hy])
  have hNum : (τ * B).trace.re ≤ B.trace.re := by
    have hNormTrace := hB.norm_trace_mul_le τ
    rw [Matrix.trace_mul_comm] at hNormTrace
    exact (Complex.re_le_norm _).trans (hNormTrace.trans
      (mul_le_of_le_one_right hTr.le hNorm))
  change 0 < recipientAngle τ x ∧ recipientAngle τ x ≤ 14
  unfold recipientAngle gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul]
  change 0 < 14 * ((τ * B).trace.re / B.trace.re) ∧ 14 * ((τ * B).trace.re / B.trace.re) ≤ 14
  exact ⟨mul_pos (by norm_num) (div_pos hx hTr),
    (mul_le_mul_of_nonneg_left ((div_le_one₀ hTr).mpr hNum) (by norm_num)).trans_eq (mul_one _)⟩


/-- Exact uncentered moments for the singly gifted dimer angle. -/
def singleGiftDimerColumnRawMoment (b k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((686 : ℕ).ascFactorial k : ℚ) *
    dimerAveragedBellTable 49 7 b 2 7 k

private theorem certifiedWeightedGammaMoment_nonneg {a m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ≤ weightedGammaMoment a w k := by
  induction m generalizing k with
  | zero => cases k <;> norm_num [weightedGammaMoment]
  | succ m ih =>
    rw [weightedGammaMoment]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (hw 0) _) (Nat.cast_nonneg _))
        (ih _ (fun i ↦ hw i.succ) _)) (Nat.cast_nonneg _)

private theorem certifiedDimerMoment_nonneg (hb : 7 ≤ b) (k : ℕ) : 0 ≤ (singleGiftDimerColumnRawMoment b k : ℝ) := by
  have hInt := dimerBellTraceValue_eq_native_average (by decide : 0 < 7) (by decide : 0 < 2)
    hb (by decide : 2 ≤ 7) 49 k
  have hBell : 0 ≤ (dimerAveragedBellTable 49 7 b 2 7 k : ℝ) := by
    rw [← hInt.2]
    apply integral_nonneg
    intro z
    let A := normalizedGaussianWishart z.1
    let B := normalizedGaussianWishart z.2
    have hA := normalizedDimerPSD z.1
    have hB := normalizedDimerPSD z.2
    change 0 ≤ dimerBellTraceValue 49 k A B
    rw [dimerBellTraceValue_eq_weightedGammaMoment (by decide : 0 < 49) k A B hA.isHermitian hB.isHermitian]
    exact div_nonneg (certifiedWeightedGammaMoment_nonneg _
      (fun i ↦ mul_nonneg (hA.eigenvalues_nonneg (finProdFinEquiv.symm i).1)
        (hB.eigenvalues_nonneg (finProdFinEquiv.symm i).2)) _) (Nat.cast_nonneg _)
  unfold singleGiftDimerColumnRawMoment
  push_cast
  positivity

private theorem certifiedDimerAngle_nat_integral (hb : 7 ≤ b) (k : ℕ) :
    Integrable (fun z : DimerDraw b ↦ dimerSpectralAngle z ^ k) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, dimerSpectralAngle z ^ k ∂(dimerAngleLaw b)) = (singleGiftDimerColumnRawMoment b k : ℝ) := by
  let g (z : DimerDraw b) := dimerSpectralAngle z ^ k
  have hg : Measurable g := measurable_certifiedDimerAngle.pow_const k
  have hG : 0 ≤ᵐ[dimerAngleLaw b] g := ae_of_all _ fun z ↦ pow_nonneg (certifiedDimerAngle_nonneg z) _
  have hM : (∫⁻ z : DimerDraw b, ENNReal.ofReal (g z) ∂(dimerAngleLaw b)) =
      ENNReal.ofReal (singleGiftDimerColumnRawMoment b k : ℝ) := by
    have h := dimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 49) (by decide : 0 < 7)
      hb (by decide : 0 < 2) (by decide : 2 ≤ 7) k
    simpa only [g, singleGiftDimerColumnRawMoment, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_ofNat, show 7 * 2 = 14 by decide, show 49 * 14 = 686 by decide, Nat.cast_ofNat] using h
  have hInt : Integrable g (dimerAngleLaw b) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hG.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hM]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG hg.aestronglyMeasurable,
    hM, ENNReal.toReal_ofReal (certifiedDimerMoment_nonneg hb k)]

private theorem certifiedDimerCenteredMoment_eq_integral (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z : DimerDraw b ↦ (1 - dimerSpectralAngle z) ^ k) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, (1 - dimerSpectralAngle z) ^ k ∂(dimerAngleLaw b)) =
        (singleGiftDimerCenteredMoment raw k : ℝ) := by
  let f (j : ℕ) (z : DimerDraw b) :=
    (Nat.choose k j : ℝ) * (-1) ^ j * dimerSpectralAngle z ^ j
  have hInt (j : ℕ) : Integrable (f j) (dimerAngleLaw b) :=
    (certifiedDimerAngle_nat_integral hb j).1.const_mul _
  have hEq (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : (∫ z, f j z ∂(dimerAngleLaw b)) =
      (Nat.choose k j : ℝ) * (-1) ^ j * raw j := by
    have hj' : j ≤ 16 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    unfold f
    rw [integral_const_mul, (certifiedDimerAngle_nat_integral hb j).2, ← hRaw j hj']
  have hBin (z : DimerDraw b) : (1 - dimerSpectralAngle z) ^ k =
      ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - dimerSpectralAngle z = (-1 : ℝ) * dimerSpectralAngle z + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ (fun j _ ↦ hInt j), ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
  unfold singleGiftDimerCenteredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hEq j hj]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

private theorem certifiedGamma_ratio_eq_descFactorial {p k : ℕ} (hp : k < p) :
    Real.Gamma (p : ℝ) / Real.Gamma ((p : ℝ) - k) = ((p - 1).descFactorial k : ℝ) := by
  have hp' : p = (p - 1) + 1 := by omega
  have hk : p - k = (p - 1 - k) + 1 := by omega
  have hR : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
  rw [← Nat.cast_sub hp.le, hk, Nat.cast_succ (p - 1 - k), hR,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega)
  rw [div_eq_iff (by positivity : ((p - 1 - k).factorial : ℝ) ≠ 0)]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

private theorem singleGiftDimerBeta_eq_gamma {k : ℕ} (hk : k < 49) :
    (singleGiftDimerBeta k : ℝ) =
      (14 : ℝ) ^ (-(k : ℝ)) * (Real.Gamma (49 - k) * Real.Gamma 686 /
        (Real.Gamma 49 * Real.Gamma (686 - (k : ℝ)))) := by
  have h₆ : k < 686 := by omega
  have hz : 0 < (49 : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have hz₆ : 0 < (686 : ℝ) - k := sub_pos.mpr (by exact_mod_cast h₆)
  have hG := certifiedGamma_ratio_eq_descFactorial hk
  have hG₆ := certifiedGamma_ratio_eq_descFactorial h₆
  simp only [Nat.cast_ofNat] at hG hG₆
  unfold singleGiftDimerBeta
  push_cast
  change ((686 - 1).descFactorial k : ℝ) / (14 ^ k * ((49 - 1).descFactorial k : ℝ)) = _
  rw [← hG₆, ← hG, Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos hz).ne', (Real.Gamma_pos_of_pos hz₆).ne',
    (Real.Gamma_pos_of_pos (by norm_num : 0 < (49 : ℝ))).ne']

private theorem certifiedDimerAngle_inverse_nat_le (hb : 0 < b) {k : ℕ} (hk : k < 49) :
    Integrable (fun z : DimerDraw b ↦ (dimerSpectralAngle z ^ k)⁻¹) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, (dimerSpectralAngle z ^ k)⁻¹ ∂(dimerAngleLaw b)) ≤ (singleGiftDimerBeta k : ℝ) := by
  let g (z : DimerDraw b) := (dimerSpectralAngle z ^ k)⁻¹
  have hg : Measurable g := (measurable_certifiedDimerAngle.pow_const _).inv
  have hG : 0 ≤ᵐ[dimerAngleLaw b] g := ae_of_all _ fun z ↦ inv_nonneg.mpr (pow_nonneg (certifiedDimerAngle_nonneg z) _)
  have hM : (∫⁻ z : DimerDraw b, ENNReal.ofReal (g z) ∂(dimerAngleLaw b)) ≤ ENNReal.ofReal (singleGiftDimerBeta k : ℝ) := by
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : InternalDraw b × ReducedDonor, ENNReal.ofReal (singleGiftDimerBeta k : ℝ) ∂(dimerCovarianceLaw b) := by
        apply lintegral_mono_ae
        filter_upwards [jointSpectralDensity_trace_one_ae hb] with y hy
        have h := checkerboardSeven_fixedDensity_angular_inverse_le hk (by decide)
          (jointSpectralDensity y) (jointSpectralDensity_posSemidef y) hy
        change (∫⁻ x : ReducedRecipient, ENNReal.ofReal (recipientAngle (jointSpectralDensity y) x ^ (-(k : ℝ)))
          ∂law (Fin 49 × (Fin 7 × Fin 2))) ≤ ENNReal.ofReal ((14 : ℝ) ^ (-(k : ℝ))) *
            ENNReal.ofReal (Real.Gamma (49 - k) * Real.Gamma 686 /
              (Real.Gamma 49 * Real.Gamma (686 - (k : ℝ)))) at h
        rw [← ENNReal.ofReal_mul (by positivity), ← singleGiftDimerBeta_eq_gamma hk] at h
        apply h.trans_eq' ?_
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (recipientAngle (jointSpectralDensity y) x ^ (-(k : ℝ))) =
          ENNReal.ofReal ((recipientAngle (jointSpectralDensity y) x ^ k)⁻¹)
        rw [Real.rpow_neg (certifiedRecipientAngle_nonneg _ (jointSpectralDensity_posSemidef y) x),
          Real.rpow_natCast]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hInt : Integrable g (dimerAngleLaw b) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hG.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hM.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG hg.aestronglyMeasurable, ← ENNReal.toReal_ofReal
    (by unfold singleGiftDimerBeta; positivity : (0 : ℝ) ≤ singleGiftDimerBeta k)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hM


private def singleGiftDimerTail (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  sqrtUpper (singleGiftDimerCenteredMoment raw 16 * singleGiftDimerBeta (2 * k))

private def singleGiftDimerPolynomial (raw : ℕ → ℚ) : ℚ :=
  ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * singleGiftDimerCenteredMoment raw j).sum

/-- The rational order-eight upper bound for the inverse angular moment.
The input is any exact table of uncentered moments through degree sixteen. -/
def singleGiftDimerAngularUpper (raw : ℕ → ℚ) : ℚ :=
  singleGiftDimerPolynomial raw + 2 *
    (singleGiftDimerTail raw 3 + 8 * singleGiftDimerTail raw 2 + 36 * singleGiftDimerTail raw 1)

/-- The rational angular certificate with a supplied comparison factor
for the order-eight inverse-cube remainder. -/
def singleGiftDimerAngularUpperWith (c : ℚ) (raw : ℕ → ℚ) : ℚ :=
  singleGiftDimerPolynomial raw + c *
    (singleGiftDimerTail raw 3 + 8 * singleGiftDimerTail raw 2 + 36 * singleGiftDimerTail raw 1)

private theorem certifiedDimerRemainder_le (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) {k : ℕ} (hk : 2 * k < 49) :
    Integrable (fun z : DimerDraw b ↦ (1 - dimerSpectralAngle z) ^ 8 * (dimerSpectralAngle z ^ k)⁻¹)
      (dimerAngleLaw b) ∧
    (∫ z : DimerDraw b, (1 - dimerSpectralAngle z) ^ 8 * (dimerSpectralAngle z ^ k)⁻¹ ∂(dimerAngleLaw b))
      ≤ (singleGiftDimerTail raw k : ℝ) := by
  let f (z : DimerDraw b) := (1 - dimerSpectralAngle z) ^ (8 : ℕ)
  let g (z : DimerDraw b) := (dimerSpectralAngle z ^ k)⁻¹
  have hf : Measurable f := (measurable_const.sub measurable_certifiedDimerAngle).pow_const _
  have hg : Measurable g := (measurable_certifiedDimerAngle.pow_const _).inv
  have hCenter := certifiedDimerCenteredMoment_eq_integral hb raw hRaw 16 (by decide)
  have hfLp : MemLp f 2 (dimerAngleLaw b) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show 8 * 2 = 16 by decide] using hCenter.1
  have hInv := certifiedDimerAngle_inverse_nat_le (by omega : 0 < b) hk
  have hgLp : MemLp g 2 (dimerAngleLaw b) := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [g, ← inv_pow, ← pow_mul, Nat.mul_comm k 2] using hInv.1
  have hNN : 0 ≤ᵐ[dimerAngleLaw b] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[dimerAngleLaw b] g :=
    ae_of_all _ fun z ↦ inv_nonneg.mpr (pow_nonneg (certifiedDimerAngle_nonneg z) _)
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNN hgNN
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [f, g, Real.rpow_ofNat, ← pow_mul, show (8 : ℕ) * 2 = 16 by decide,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound
  have hC0 : 0 ≤ (singleGiftDimerCenteredMoment raw 16 : ℝ) := by
    rw [← hCenter.2]
    exact integral_nonneg (fun _ ↦ by positivity)
  have hCQ : 0 ≤ singleGiftDimerCenteredMoment raw 16 := by exact_mod_cast hC0
  refine ⟨hfLp.integrable_mul hgLp, hBound.trans ?_⟩
  rw [hCenter.2, ← Real.sqrt_mul hC0]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv.2 hC0)).trans ?_
  simpa only [Rat.cast_mul, singleGiftDimerTail] using
    sqrt_le_sqrtUpper (mul_nonneg hCQ (by unfold singleGiftDimerBeta; positivity :
      0 ≤ singleGiftDimerBeta (2 * k)))

private theorem certifiedDimerPolynomial_integral (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) :
    Integrable (fun z : DimerDraw b ↦ inverseTaylorEight (8 / 3) (dimerSpectralAngle z)) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, inverseTaylorEight (8 / 3) (dimerSpectralAngle z) ∂(dimerAngleLaw b)) =
        (singleGiftDimerPolynomial raw : ℝ) := by
  have hInt (j : ℕ) (hj : j ∈ Finset.range 8) :
      Integrable (fun z : DimerDraw b ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - dimerSpectralAngle z) ^ j)
        (dimerAngleLaw b) := (certifiedDimerCenteredMoment_eq_integral hb raw hRaw j
          ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans (by decide))).1.const_mul _
  unfold inverseTaylorEight
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, singleGiftDimerPolynomial, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, (certifiedDimerCenteredMoment_eq_integral hb raw hRaw j
    ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans (by decide))).2]
  simp only [Function.comp_apply, Rat.cast_mul]

private theorem certifiedDimerAngular_inverse_le_with (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) (c : ℚ) (hc : 0 ≤ c)
    (hTaylor : ∀ x : ℝ, 0 < x → x ≤ 14 →
      x ^ (-(8 / 3 : ℝ)) ≤ inverseTaylorEight (8 / 3) x +
        (c : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹))) :
    Integrable (fun z : DimerDraw b ↦ dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, dimerSpectralAngle z ^ (-(8 / 3 : ℝ)) ∂(dimerAngleLaw b)) ≤
        (singleGiftDimerAngularUpperWith c raw : ℝ) := by
  let μ := dimerAngleLaw b
  let X (z : DimerDraw b) := dimerSpectralAngle z
  let T (z : DimerDraw b) := inverseTaylorEight (8 / 3) (X z)
  let r (k : ℕ) (z : DimerDraw b) := (1 - X z) ^ 8 * (X z ^ k)⁻¹
  let R (z : DimerDraw b) := r 3 z + 8 * r 2 z + 36 * r 1 z
  let f (z : DimerDraw b) := X z ^ (-(8 / 3 : ℝ))
  have hT := certifiedDimerPolynomial_integral hb raw hRaw
  have h₁ := certifiedDimerRemainder_le hb raw hRaw (k := 1) (by decide)
  have h₂ := certifiedDimerRemainder_le hb raw hRaw (k := 2) (by decide)
  have h₃ := certifiedDimerRemainder_le hb raw hRaw (k := 3) (by decide)
  have hI₂ : Integrable (fun z ↦ 8 * r 2 z) μ := h₂.1.const_mul _
  have hI₁ : Integrable (fun z ↦ 36 * r 1 z) μ := h₁.1.const_mul _
  have hI₃₂ : Integrable (fun z ↦ r 3 z + 8 * r 2 z) μ := h₃.1.add hI₂
  have hR : Integrable R μ := hI₃₂.add hI₁
  have hRest : Integrable (fun z ↦ T z + (c : ℝ) * R z) μ := hT.1.add (hR.const_mul _)
  have hf : Measurable f := measurable_certifiedDimerAngle.pow_const _
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun z ↦ Real.rpow_nonneg (certifiedDimerAngle_nonneg z) _
  have hBound : ∀ᵐ z ∂μ, f z ≤ T z + (c : ℝ) * R z := by
    filter_upwards [certifiedDimerAngle_pos_le_ae (by omega : 0 < b)] with z hz
    have h := hTaylor (X z) hz.1 hz.2
    change X z ^ (-(8 / 3 : ℝ)) ≤ T z + _ at h
    convert h using 1
    unfold R r
    simp only [pow_one]
    ring
  have hfInt : Integrable f μ := hRest.mono' hf.aestronglyMeasurable (by
    filter_upwards [hf0, hBound] with z hNN hle
    rwa [Real.norm_of_nonneg hNN])
  refine ⟨hfInt, ?_⟩
  calc
    _ ≤ ∫ z, T z + (c : ℝ) * R z ∂μ := integral_mono_ae hfInt hRest hBound
    _ = (singleGiftDimerPolynomial raw : ℝ) +
        (c : ℝ) * ((∫ z, r 3 z ∂μ) + 8 * (∫ z, r 2 z ∂μ) + 36 * ∫ z, r 1 z ∂μ) := by
      rw [integral_add hT.1 (hR.const_mul _), integral_const_mul, hT.2]
      unfold R
      rw [integral_add hI₃₂ hI₁, integral_add h₃.1 hI₂, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have hc' : (0 : ℝ) ≤ (c : ℝ) := Rat.cast_nonneg.mpr hc
      simp only [singleGiftDimerAngularUpperWith, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      gcongr
      · exact h₃.2
      · exact h₂.2
      · exact h₁.2

private theorem certifiedDimerAngular_inverse_le (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) :
    Integrable (fun z : DimerDraw b ↦ dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, dimerSpectralAngle z ^ (-(8 / 3 : ℝ)) ∂(dimerAngleLaw b)) ≤
        (singleGiftDimerAngularUpper raw : ℝ) := by
  apply certifiedDimerAngular_inverse_le_with hb raw hRaw 2 (by norm_num)
  intro x hx hx14
  simpa only [Rat.cast_ofNat] using inverse_eightThird_le_taylor_eight hx hx14

/-- The analytic part of the inverse angular estimate. The hypotheses
may name any exact implementation of the positive moments. -/
theorem singleGiftDimerColumnAngular_lintegral_le (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j) :
    (∫⁻ z : DimerDraw b, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(dimerAngleLaw b)) ≤
      ENNReal.ofReal (singleGiftDimerAngularUpper raw : ℝ) := by
  have h := certifiedDimerAngular_inverse_le hb raw hRaw
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (certifiedDimerAngle_nonneg z) _)]
  exact ENNReal.ofReal_le_ofReal h.2

/-- The independent radius at the rank-compressed dimer endpoint. -/
def singleGiftDimerRadius (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (checkerboardSevenRadialMoment n (8 / 3))

private theorem dimerRadial_lintegral_eq {I : Type*} [Fintype I] {a : ℕ}
    {n : ℕ} (hn : 3 < n) (hShape : a * Fintype.card I = n) :
    (∫⁻ x : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial x ^ (-(8 / 3 : ℝ)))
      ∂law (Fin a × I)) = singleGiftDimerRadius n := by
  have hm : 0 < a * Fintype.card I := by omega
  have hs : 0 < ((a * Fintype.card I : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
    rw [hShape]
    have hn' : (3 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [gaussianWishartRadial_rpow_lintegral hm hs]
  simp only [hShape, neg_neg, ← sub_eq_add_neg, singleGiftDimerRadius,
    checkerboardSevenRadialMoment, mul_div_assoc]

private theorem dimerWishartRadial_nonneg {I : Type*} [Fintype I] {a : ℕ} (x : Sample (Fin a × I)) :
    0 ≤ gaussianWishartRadial x := by
  rw [gaussianWishartRadial_eq_norm_sq]
  positivity

private theorem measurable_internalDimerRadial : Measurable (gaussianWishartRadial : InternalDraw b → ℝ) := by
  change Measurable (fun w : InternalDraw b ↦ gaussianWishartRadial w)
  simp_rw [gaussianWishartRadial_eq_norm_sq]
  fun_prop

/-- The exact rank-two reduction keeps the internal white density and its radius. -/
def singleGiftDimerColumnCompressedReadout (z : DimerDraw b) : ℝ :=
  gaussianWishartRadial z.1.1 * gaussianProbeTrace (jointSpectralDensity z.1) z.2

private theorem measurable_singleGiftDimerColumnCompressedReadout : Measurable (singleGiftDimerColumnCompressedReadout (b := b)) :=
  (measurable_internalDimerRadial.comp (measurable_fst.comp measurable_fst)).mul
    measurable_compressedDimerProbe

private theorem certifiedCompressedDimer_inverse_factor (hb : 7 ≤ b) :
    (∫⁻ z : DimerDraw b, ENNReal.ofReal (singleGiftDimerColumnCompressedReadout z ^ (-(8 / 3 : ℝ))) ∂(dimerAngleLaw b)) =
      singleGiftDimerRadius 686 * singleGiftDimerRadius (7 * b) *
        ∫⁻ z : DimerDraw b, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(dimerAngleLaw b) := by
  let s : ℝ := -(8 / 3)
  let Q (z : DimerDraw b) := ENNReal.ofReal (dimerSpectralAngle z ^ s)
  let R (w : InternalDraw b) := ENNReal.ofReal (gaussianWishartRadial w ^ s)
  let A (z : InternalDraw b × ReducedDonor) := ∫⁻ x : ReducedRecipient, Q (z, x) ∂law (Fin 49 × (Fin 7 × Fin 2))
  let B (w : InternalDraw b) := ∫⁻ d : ReducedDonor, A (w, d) ∂law (Fin 7 × Fin 2)
  have hQ : Measurable Q := (measurable_certifiedDimerAngle.pow_const _).ennreal_ofReal
  have hR : Measurable R := (measurable_internalDimerRadial.pow_const _).ennreal_ofReal
  have hA : Measurable A := hQ.lintegral_prod_right'
  have hB : Measurable B := hA.lintegral_prod_right'
  have hSlice (z : InternalDraw b × ReducedDonor) :
      (∫⁻ x : ReducedRecipient, ENNReal.ofReal (singleGiftDimerColumnCompressedReadout (z, x) ^ s)
        ∂law (Fin 49 × (Fin 7 × Fin 2))) = singleGiftDimerRadius 686 * (R z.1 * A z) := by
    have hEq (x : ReducedRecipient) :
        ENNReal.ofReal (singleGiftDimerColumnCompressedReadout (z, x) ^ s) =
          R z.1 * ENNReal.ofReal (gaussianProbeTrace (jointSpectralDensity z) x ^ s) := by
      have hp : 0 ≤ gaussianProbeTrace (jointSpectralDensity z) x := by
        unfold gaussianProbeTrace
        exact (Complex.nonneg_iff.mp ((jointSpectralDensity_posSemidef z).trace_mul_nonneg
          (gaussianProbeMatrix_posSemidef x))).1
      unfold singleGiftDimerColumnCompressedReadout R
      rw [Real.mul_rpow (dimerWishartRadial_nonneg _) hp,
        ENNReal.ofReal_mul (Real.rpow_nonneg (dimerWishartRadial_nonneg _) _)]
    simp_rw [hEq]
    rw [lintegral_const_mul _ ((measurable_gaussianProbeTrace _).pow_const _).ennreal_ofReal,
      recipientProbe_radial_angle_lintegral (by decide : 0 < 49) _ (jointSpectralDensity_posSemidef z),
      dimerRadial_lintegral_eq (I := Fin 7 × Fin 2) (a := 49) (by decide : 3 < 686) (by decide)]
    change R z.1 * (singleGiftDimerRadius 686 * A z) = _
    ac_rfl
  have hAngle :
      (∫⁻ z : DimerDraw b, Q z ∂(dimerAngleLaw b)) =
        ∫⁻ w : InternalDraw b, B w ∂law (Fin b × Fin 7) := by
    rw [lintegral_prod _ hQ.aemeasurable]
    change (∫⁻ y, A y ∂(dimerCovarianceLaw b)) = _
    rw [lintegral_prod _ hA.aemeasurable]
  have hWhite :
      (∫⁻ w : InternalDraw b, R w * B w ∂law (Fin b × Fin 7)) =
        singleGiftDimerRadius (7 * b) * ∫⁻ w : InternalDraw b, B w ∂law (Fin b × Fin 7) := by
    let F (r : ℝ) := ENNReal.ofReal ((r ^ 2 / (2 * (b : ℝ) * 7)) ^ s)
    have hF : Measurable F := ((measurable_id'.pow_const (2 : ℕ)).div_const _ |>.pow_const s).ennreal_ofReal
    have hFB (w : InternalDraw b) : R w = F ‖w‖ := by
      unfold R F
      rw [gaussianWishartRadial_eq_norm_sq]
      simp [Fintype.card_fin, mul_assoc]
    have hScale (r : ℝ) (hr : 0 < r) (w : InternalDraw b) : B (r • w) = B w := by
      unfold B A Q dimerSpectralAngle
      simp only [normalizedGaussianWishart_real_smul hr.ne']
    simp_rw [hFB]
    let : Nonempty (Fin b × Fin 7) := ⟨(⟨0, by omega⟩, 0)⟩
    rw [gaussianLaw_radial_angular_lintegral F B hF hB hScale]
    simp_rw [← hFB]
    rw [dimerRadial_lintegral_eq (I := Fin 7) (a := b) (by omega : 3 < 7 * b)
      (by simp [Nat.mul_comm])]
  rw [lintegral_prod _ (measurable_singleGiftDimerColumnCompressedReadout.pow_const s).ennreal_ofReal.aemeasurable]
  simp_rw [hSlice]
  let G (y : InternalDraw b × ReducedDonor) := R y.1 * A y
  have hG : Measurable G := (hR.comp measurable_fst).mul hA
  change (∫⁻ y, singleGiftDimerRadius 686 * G y ∂(dimerCovarianceLaw b)) =
    singleGiftDimerRadius 686 * singleGiftDimerRadius (7 * b) * ∫⁻ z, Q z ∂(dimerAngleLaw b)
  rw [lintegral_const_mul _ hG, lintegral_prod _ hG.aemeasurable]
  unfold G
  have hSplit (w : InternalDraw b) :
      (∫⁻ d : ReducedDonor, R w * A (w, d) ∂law (Fin 7 × Fin 2)) = R w * B w :=
    lintegral_const_mul _ (hA.comp (measurable_const.prodMk measurable_id))
  simp_rw [hSplit]
  rw [hWhite, ← hAngle, ← mul_assoc]

/-- Independent native white, donor, and recipient arrays before
rank-two compression of the donated leg. -/
abbrev SingleGiftDimerColumnNativeDraw (b : ℕ) :=
  (InternalDraw b × Sample (Fin 2 × Fin 7)) × Sample (Fin 49 × (Fin 7 × Fin 7))

/-- The original joint Gaussian law of the three local tensors. -/
abbrev singleGiftDimerColumnNativeLaw (b : ℕ) : Measure (SingleGiftDimerColumnNativeDraw b) :=
  ((law (Fin b × Fin 7)).prod (law (Fin 2 × Fin 7))).prod (law (Fin 49 × (Fin 7 × Fin 7)))

/-- The native scalar readout, with the mean-one white radius
multiplying the Gaussian probe at the black endpoint. -/
def singleGiftDimerColumnNativeReadout (z : SingleGiftDimerColumnNativeDraw b) : ℝ :=
  gaussianWishartRadial z.1.1 *
    gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ donorDensity z.1.2) z.2

private theorem measurable_certifiedDonorDensity (i j : Fin 7) :
    Measurable (fun y : Sample (Fin 2 × Fin 7) ↦ donorDensity y i j) := by
  let A (y : Sample (Fin 2 × Fin 7)) := donorMatrix y * (donorMatrix y)ᴴ
  have hEntry (i j : Fin 7) : Measurable (fun y : Sample (Fin 2 × Fin 7) ↦ A y i j) := by
    simp only [A, donorMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, coordinate_apply]
    fun_prop
  have hTrace : Measurable (fun y : Sample (Fin 2 × Fin 7) ↦ (A y).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun k _ ↦ hEntry k k)
  exact hTrace.inv.smul (hEntry i j)

private theorem measurable_singleGiftDimerColumnNativeReadout : Measurable (singleGiftDimerColumnNativeReadout (b := b)) := by
  have hP : Measurable (fun z : SingleGiftDimerColumnNativeDraw b ↦
      gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ donorDensity z.1.2) z.2) := by
    apply measurable_dimerProbe_joint (a := 49) (I := Fin 7 × Fin 7)
      (ρ := fun y : InternalDraw b × Sample (Fin 2 × Fin 7) ↦
        normalizedGaussianWishart y.1 ⊗ₖ donorDensity y.2)
    intro i j
    change Measurable (fun y : InternalDraw b × Sample (Fin 2 × Fin 7) ↦
      normalizedGaussianWishart y.1 i.1 j.1 * donorDensity y.2 i.2 j.2)
    exact ((measurable_dimerNormalizedEntry i.1 j.1).comp measurable_fst).mul
      ((measurable_certifiedDonorDensity i.2 j.2).comp measurable_snd)
  exact (measurable_internalDimerRadial.comp (measurable_fst.comp measurable_fst)).mul hP

/-- The donated leg can be compressed under the actual independent
Gaussian law without changing the readout distribution. -/
theorem singleGiftDimerColumnNative_compressed_lintegral (hb : 0 < b) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b, f (singleGiftDimerColumnNativeReadout z) ∂(singleGiftDimerColumnNativeLaw b)) =
      ∫⁻ z : DimerDraw b, f (singleGiftDimerColumnCompressedReadout z) ∂(dimerAngleLaw b) := by
  let ν := (law (Fin b × Fin 7)).prod (law (Fin 2 × Fin 7))
  let E (z : InternalDraw b × Sample (Fin 2 × Fin 7)) : InternalDraw b × ReducedDonor :=
    (z.1, oppositeDonorSample 7 z.2)
  have hE : MeasurePreserving E ν (dimerCovarianceLaw b) :=
    (MeasurePreserving.id (law (Fin b × Fin 7))).prod (oppositeDonorSample_measurePreserving 7)
  have hC : Measurable (fun z : DimerDraw b ↦ f (singleGiftDimerColumnCompressedReadout z)) :=
    hf.comp measurable_singleGiftDimerColumnCompressedReadout
  have hN : Measurable (fun z : SingleGiftDimerColumnNativeDraw b ↦ f (singleGiftDimerColumnNativeReadout z)) :=
    hf.comp measurable_singleGiftDimerColumnNativeReadout
  rw [lintegral_prod _ hN.aemeasurable, lintegral_prod _ hC.aemeasurable]
  calc
    _ = ∫⁻ y : InternalDraw b × Sample (Fin 2 × Fin 7),
        (∫⁻ x : ReducedRecipient, f (singleGiftDimerColumnCompressedReadout (E y, x))
          ∂law (Fin 49 × (Fin 7 × Fin 2))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (normalizedDimer_trace_one_ae (I := Fin 7) hb)] with y hy
      let g (t : ℝ) := f (gaussianWishartRadial y.1 * t)
      have hg : Measurable g := hf.comp (measurable_id'.const_mul _)
      exact native_dimer_singleGift_conditional_lintegral (by decide : 2 ≤ 7) 49 _
        (normalizedDimerPSD y.1) hy y.2 g hg
    _ = _ := hE.lintegral_comp hC.lintegral_prod_right'

/-- The native inverse moment factors into both independent radii and
the certified angular moment for any admissible white column count. -/
theorem singleGiftDimerColumnNative_inverse_factor (hb : 7 ≤ b) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b,
        ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ))) ∂(singleGiftDimerColumnNativeLaw b)) =
      singleGiftDimerRadius 686 * singleGiftDimerRadius (7 * b) *
        ∫⁻ z : DimerDraw b, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(dimerAngleLaw b) := by
  let f (t : ℝ) := ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))
  have hf : Measurable f := ((measurable_id' (α := ℝ)).pow_const _).ennreal_ofReal
  exact (singleGiftDimerColumnNative_compressed_lintegral (by omega : 0 < b) f hf).trans (certifiedCompressedDimer_inverse_factor hb)

private theorem singleGiftDimerColumnNative_bound (hb : 7 ≤ b)
    {bound p : ℚ} (hp : 0 ≤ p)
    (hAngular : Integrable (fun z : DimerDraw b ↦ dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) (dimerAngleLaw b) ∧
      (∫ z : DimerDraw b, dimerSpectralAngle z ^ (-(8 / 3 : ℝ)) ∂(dimerAngleLaw b)) ≤ (bound : ℝ))
    (hNumeric : radialMajorantQ 686 * radialMajorantQ (7 * b) * bound ^ 3 ≤ p ^ 3) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b,
        ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂(singleGiftDimerColumnNativeLaw b)) ≤ ENNReal.ofReal (p : ℝ) := by
  let R := checkerboardSevenRadialMoment 686 (8 / 3)
  let S := checkerboardSevenRadialMoment (7 * b) (8 / 3)
  let U : ℝ := bound
  have hShape : (14 : ℝ) ≤ 7 * (b : ℝ) := by
    have hb' : (7 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have radial_nonneg (n : ℝ) (hn : 14 ≤ n) : 0 ≤ checkerboardSevenRadialMoment n (8 / 3) := by
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (show 0 < n - 8 / 3 by linarith),
      Real.Gamma_pos_of_pos (show 0 < n by linarith)]
  have hR : 0 ≤ R := radial_nonneg 686 (by norm_num)
  have hS : 0 ≤ S := radial_nonneg _ hShape
  have hU : 0 ≤ U := (integral_nonneg fun z : DimerDraw b ↦
    Real.rpow_nonneg (certifiedDimerAngle_nonneg z) _).trans hAngular.2
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hRc : R ^ 3 ≤ checkerboardSevenRadialMajorant 686 :=
    checkerboardSeven_radial_cube_le_majorant (by norm_num)
  have hSc : S ^ 3 ≤ checkerboardSevenRadialMajorant (7 * b) :=
    checkerboardSeven_radial_cube_le_majorant hShape
  have hC : checkerboardSevenRadialMajorant 686 * checkerboardSevenRadialMajorant (7 * b) *
      U ^ 3 ≤ (p : ℝ) ^ 3 := by
    have hCast := Rat.cast_le (K := ℝ).mpr hNumeric
    simpa only [Rat.cast_mul, Rat.cast_pow, radialMajorantQ_cast, Nat.cast_ofNat, Nat.cast_mul, U] using hCast
  have hBound : R * S * U ≤ (p : ℝ) := by
    have hCubed : (R * S * U) ^ 3 ≤ (p : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hRc hSc (pow_nonneg hS _) ((pow_nonneg hR 3).trans hRc))
        (pow_nonneg hU 3)).trans hC
    by_contra! hh
    exact (not_lt_of_ge hCubed) (pow_lt_pow_left₀ hh hpR (by decide : 3 ≠ 0))
  rw [singleGiftDimerColumnNative_inverse_factor hb]
  have hL : (∫⁻ z : DimerDraw b, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ)))
      ∂(dimerAngleLaw b)) ≤ ENNReal.ofReal U := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAngular.1
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (certifiedDimerAngle_nonneg z) _)]
    exact ENNReal.ofReal_le_ofReal hAngular.2
  refine (mul_le_mul' le_rfl hL).trans ?_
  simp only [singleGiftDimerRadius, Nat.cast_mul, Nat.cast_ofNat]
  change ENNReal.ofReal R * ENNReal.ofReal S * ENNReal.ofReal U ≤ ENNReal.ofReal (p : ℝ)
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hS)]
  exact ENNReal.ofReal_le_ofReal hBound

/-- An exact raw moment table and its rational cube comparison imply
the native bound at a fixed 49-row, singly gifted dimer. -/
theorem singleGiftDimerColumnNative_inverse_endpoint_of_table (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j)
    {p : ℚ} (hp : 0 ≤ p)
    (hNumeric : radialMajorantQ 686 * radialMajorantQ (7 * b) *
      singleGiftDimerAngularUpper raw ^ 3 ≤ p ^ 3) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b,
        ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂(singleGiftDimerColumnNativeLaw b)) ≤ ENNReal.ofReal (p : ℝ) := by
  exact singleGiftDimerColumnNative_bound hb hp (certifiedDimerAngular_inverse_le hb raw hRaw) hNumeric

/-- Assemble the two independent radii with any valid angular
Taylor bound of the stated form. -/
theorem singleGiftDimerColumnNative_inverse_endpoint_of_taylor (hb : 7 ≤ b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerColumnRawMoment b j)
    {c p : ℚ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hTaylor : ∀ x : ℝ, 0 < x → x ≤ 14 →
      x ^ (-(8 / 3 : ℝ)) ≤
        (∑ j ∈ Finset.range 8, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - x) ^ j) +
          (c : ℝ) * ((1 - x) ^ 8 * ((x ^ 3)⁻¹ + 8 * (x ^ 2)⁻¹ + 36 * x⁻¹)))
    (hNumeric : radialMajorantQ 686 * radialMajorantQ (7 * b) *
      singleGiftDimerAngularUpperWith c raw ^ 3 ≤ p ^ 3) :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw b,
      ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂(singleGiftDimerColumnNativeLaw b)) ≤ ENNReal.ofReal (p : ℝ) :=
  singleGiftDimerColumnNative_bound hb hp
    (certifiedDimerAngular_inverse_le_with hb raw hRaw c hc hTaylor) hNumeric

/-- Equivalently the native readout pairs the raw white covariance
with the original donated density and divides the resulting probe by seven. -/
theorem singleGiftDimerColumnNativeReadout_eq_probe_div_seven (hb : 0 < b) :
    ∀ᵐ z : SingleGiftDimerColumnNativeDraw b ∂(singleGiftDimerColumnNativeLaw b),
      singleGiftDimerColumnNativeReadout z =
        gaussianProbeTrace (gaussianProbeMatrix z.1.1 ⊗ₖ donorDensity z.1.2) z.2 / 7 := by
  have hWhite : ∀ᵐ y : InternalDraw b × Sample (Fin 2 × Fin 7)
      ∂(law (Fin b × Fin 7)).prod (law (Fin 2 × Fin 7)), 0 < (gaussianProbeMatrix y.1).trace.re :=
    Measure.quasiMeasurePreserving_fst.ae (dimerProbeTrace_ae_pos (I := Fin 7) hb)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWhite] with z hz
  unfold singleGiftDimerColumnNativeReadout gaussianWishartRadial normalizedGaussianWishart
  rw [Matrix.smul_kronecker]
  unfold gaussianProbeTrace
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Fintype.card_fin]
  field_simp [hz.ne']
  norm_num [mul_comm]

#print axioms inverse_eightThird_le_taylor_eight
#print axioms inverse_eightThird_le_taylor_eight_on
#print axioms singleGiftDimerColumnNativeReadout_eq_probe_div_seven
#print axioms singleGiftDimerColumnAngular_lintegral_le
#print axioms singleGiftDimerColumnNative_compressed_lintegral
#print axioms singleGiftDimerColumnNative_inverse_factor
#print axioms singleGiftDimerColumnNative_inverse_endpoint_of_table
#print axioms singleGiftDimerColumnNative_inverse_endpoint_of_taylor

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
