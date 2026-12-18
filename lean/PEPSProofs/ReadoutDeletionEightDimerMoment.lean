import PEPSProofs.ReadoutDeletionEightAngularIndependence
import PEPSProofs.ReadoutWishartAlignment

/-! Exact separation of the normalized Frobenius product moment into
two scalar Gamma moments and the normalized Wishart overlap moment. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal Matrix MatrixOrder ComplexOrder BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def wishartEntryEquiv {I : Type*} [Fintype I] (p : ℕ) :
    Fin p × I ≃ Fin (p * Fintype.card I) :=
  (Fintype.equivFin _).trans (finCongr (by simp))

private theorem gaussianWishartRadial_eq_columnEnergy {I : Type*} [Fintype I] {p : ℕ}
    (x : Sample (Fin p × I)) :
    gaussianWishartRadial x = gaussianColumnEnergy (reindexSample (wishartEntryEquiv p) x) /
      (p * Fintype.card I : ℕ) := by
  rw [gaussianWishartRadial_eq_norm_sq, ← (reindexSample (wishartEntryEquiv p)).norm_map x,
    seedRow_norm_sq, Nat.cast_mul, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem gaussianWishartTrace_ae_pos {I : Type*} [Fintype I] [Nonempty I]
    {p : ℕ} (hp : 0 < p) :
    ∀ᵐ x : Sample (Fin p × I) ∂law (Fin p × I), 0 < (gaussianProbeMatrix x).trace.re := by
  have hI : 0 < Fintype.card I := Fintype.card_pos
  have hP := (reindexSample_measurePreserving (wishartEntryEquiv (I := I) p)).quasiMeasurePreserving
  have h := hP.ae (gaussianColumnEnergy_ae_pos (Nat.mul_pos hp hI))
  filter_upwards [h] with x hX
  have hR : 0 < gaussianWishartRadial x := by
    rw [gaussianWishartRadial_eq_columnEnergy]
    exact div_pos hX (by exact_mod_cast Nat.mul_pos hp hI)
  exact (div_pos_iff_of_pos_right (by exact_mod_cast hI)).mp hR

/-- The exact power moment of the unit-mean radial covariance weight. -/
theorem gaussianWishartRadial_rpow_lintegral {I : Type*} [Fintype I] {p : ℕ} {s : ℝ}
    (hm : 0 < p * Fintype.card I) (hms : 0 < (p * Fintype.card I : ℕ) + s) :
    (∫⁻ x, ENNReal.ofReal (gaussianWishartRadial x ^ s) ∂law (Fin p × I)) =
      ENNReal.ofReal ((p * Fintype.card I : ℕ) ^ (-s) *
        (Real.Gamma ((p * Fintype.card I : ℕ) + s) / Real.Gamma (p * Fintype.card I : ℕ))) := by
  let m : ℝ := (p * Fintype.card I : ℕ)
  have hm' : 0 < m := by unfold m; exact_mod_cast hm
  let f (t : ℝ) := ENNReal.ofReal ((t / m) ^ s)
  have hf : Measurable f := ((measurable_id'.div_const _).pow_const _).ennreal_ofReal
  have hMap := (gaussianColumnEnergy_measurePreserving_gamma hm).comp
    (reindexSample_measurePreserving (wishartEntryEquiv p))
  simp_rw [gaussianWishartRadial_eq_columnEnergy]
  change (∫⁻ x, f (gaussianColumnEnergy (reindexSample (wishartEntryEquiv p) x)) ∂law (Fin p × I)) = _
  have hComp := hMap.lintegral_comp hf
  change (∫⁻ x, f (gaussianColumnEnergy (reindexSample (wishartEntryEquiv p) x)) ∂law (Fin p × I)) = _ at hComp
  rw [hComp]
  have hNonneg : ∀ᵐ t : ℝ ∂gammaMeasure m 1, 0 ≤ t := by
    have hDensity : Measurable (gammaPDF m 1) := (measurable_gammaPDFReal m 1).ennreal_ofReal
    unfold gammaMeasure
    rw [ae_withDensity_iff hDensity]
    exact ae_of_all _ fun t ht ↦ le_of_not_gt fun hn ↦ ht (gammaPDF_of_neg hn)
  have hEq : f =ᵐ[gammaMeasure m 1] fun t ↦ ENNReal.ofReal (m ^ (-s)) * ENNReal.ofReal (t ^ s) := by
    filter_upwards [hNonneg] with t ht
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hm'.le _)]
    dsimp [f]
    rw [Real.div_rpow ht hm'.le, Real.rpow_neg hm'.le, div_eq_inv_mul]
  rw [lintegral_congr_ae hEq,
    lintegral_const_mul (f := fun t ↦ ENNReal.ofReal (t ^ s)) _
      ((measurable_id'.pow_const _).ennreal_ofReal),
    readoutGamma_rpow_lintegral hm' hms, ← ENNReal.ofReal_mul (Real.rpow_nonneg hm'.le _)]

private theorem measurable_gaussianWishartAngular {I : Type*} [Fintype I] [DecidableEq I]
    {a b : ℕ} :
    Measurable (fun z : Sample (Fin a × I) × Sample (Fin b × I) ↦ gaussianWishartAngular z.1 z.2) := by
  have hMat {p : ℕ} (i j : I) : Measurable (fun x : Sample (Fin p × I) ↦ gaussianProbeMatrix x i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hTrace {p : ℕ} : Measurable (fun x : Sample (Fin p × I) ↦ (gaussianProbeMatrix x).trace.re) :=
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hMat i i)
  have hNorm (i j : I) : Measurable (fun x : Sample (Fin a × I) ↦ normalizedGaussianWishart x i j) :=
    hTrace.inv.smul (hMat i j)
  have hNum : Measurable (fun z : Sample (Fin a × I) × Sample (Fin b × I) ↦
      gaussianProbeTrace (normalizedGaussianWishart z.1) z.2) :=
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      Finset.measurable_fun_sum _ fun j _ ↦ ((hNorm i j).comp measurable_fst).mul ((hMat j i).comp measurable_snd))
  exact (hNum.div ((measurable_gaussianProbeTrace _).comp measurable_snd)).const_mul _

private theorem gaussianWishartAngular_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {a b : ℕ} (x : Sample (Fin a × I)) (y : Sample (Fin b × I)) :
    0 ≤ gaussianWishartAngular x y := by
  have hx := gaussianProbeMatrix_posSemidef x
  have hy := gaussianProbeMatrix_posSemidef y
  have hτ : (normalizedGaussianWishart x).PosSemidef := by
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp hx.trace_nonneg).1)
      (Matrix.nonneg_iff_posSemidef.mpr hx)
  unfold gaussianWishartAngular gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul]
  exact mul_nonneg (by positivity)
    (div_nonneg (Complex.nonneg_iff.mp (hτ.trace_mul_nonneg hy)).1
      (Complex.nonneg_iff.mp hy.trace_nonneg).1)

/-- The native two-matrix Frobenius power is the product of the two
independent radial moments and the angular power moment. This holds
for all real powers, including the inverse powers in the dimer bound. -/
theorem gaussianDimerFrobenius_rpow_lintegral {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (gaussianDimerFrobenius (I := I) (a := a) (b := b) z.1 z.2 ^ s)
      ∂(law (Fin a × I)).prod (law (Fin b × I))) =
      (∫⁻ x, ENNReal.ofReal (gaussianWishartRadial (I := I) (p := a) x ^ s) ∂law (Fin a × I)) *
        (∫⁻ y, ENNReal.ofReal (gaussianWishartRadial (I := I) (p := b) y ^ s) ∂law (Fin b × I)) *
        ∫⁻ z, ENNReal.ofReal (gaussianWishartAngular (I := I) (a := a) (b := b) z.1 z.2 ^ s)
          ∂(law (Fin a × I)).prod (law (Fin b × I)) := by
  let _ : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let _ : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  have hI : 0 < Fintype.card I := Fintype.card_pos
  let f (p : ℕ) (t : ℝ) := ENNReal.ofReal ((t ^ 2 / (2 * p * Fintype.card I)) ^ s)
  let W := fun z : Sample (Fin a × I) × Sample (Fin b × I) ↦ ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ s)
  have hf (p : ℕ) : Measurable (f p) :=
    ((measurable_id'.pow_const (2 : ℕ)).div_const _ |>.pow_const s).ennreal_ofReal
  have hW : Measurable W := (measurable_gaussianWishartAngular.pow_const _).ennreal_ofReal
  have hF := gaussianLaw_prod_radial_angular_lintegral (f a) (f b) W (hf a) (hf b) hW
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).1])
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).2])
  simp only [f, ← gaussianWishartRadial_eq_norm_sq] at hF
  rw [← hF]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (gaussianWishartTrace_ae_pos (I := I) ha),
    Measure.quasiMeasurePreserving_snd.ae (gaussianWishartTrace_ae_pos (I := I) hb)] with z hx hy
  have hX : 0 ≤ gaussianWishartRadial z.1 := div_nonneg hx.le (by positivity)
  have hY : 0 ≤ gaussianWishartRadial z.2 := div_nonneg hy.le (by positivity)
  rw [gaussianDimerFrobenius_eq_radial_mul_angular _ _ ha hb hI hx hy,
    Real.mul_rpow (mul_nonneg hX hY) (gaussianWishartAngular_nonneg _ _), Real.mul_rpow hX hY,
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hX _)]

end PEPSProofs.ReadoutBorn
