import PEPSProofs.ReadoutDeletionEightBetaMoments

/-! The exact beta domination for the angular part of a product of
two independent Gaussian matrices. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Divide the Gaussian covariance by its trace. -/
def normalizedGaussianWishart {I : Type*} [Fintype I] {p : ℕ}
    (x : Sample (Fin p × I)) : Matrix I I ℂ :=
  (gaussianProbeMatrix x).trace.re⁻¹ • gaussianProbeMatrix x

/-- The angular quantity of the Gaussian dimer, with the conventional
factor equal to the virtual dimension. -/
def gaussianWishartAngular {I : Type*} [Fintype I] [DecidableEq I] {a b : ℕ}
    (x : Sample (Fin a × I)) (y : Sample (Fin b × I)) : ℝ :=
  (Fintype.card I : ℝ) * gaussianWishartNormalizedProbe (normalizedGaussianWishart x) y

theorem gaussianProbeMatrix_trace_re_ae_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℕ} (ha : 0 < a) : ∀ᵐ x : Sample (Fin a × I) ∂law (Fin a × I), 0 < (gaussianProbeMatrix x).trace.re := by
  have hP : ∀ᵐ x : Sample (Fin a × I) ∂law (Fin a × I), ∀ i, 0 < gaussianColumnMean (gaussianArrayColumns x i) := by
    rw [ae_all_iff]
    intro i
    have hE := (measurePreserving_eval (fun _ : I ↦ law (Fin a)) i).comp (gaussianArrayColumns_measurePreserving a)
    have hM : ∀ᵐ x ∂law (Fin a), 0 < gaussianColumnMean x :=
      (gaussianColumnEnergy_ae_pos ha).mono fun _ hx ↦ div_pos hx (by exact_mod_cast ha)
    exact hE.quasiMeasurePreserving.ae hM
  filter_upwards [hP] with x hx
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
  let i : I := Classical.choice ‹Nonempty I›
  exact Finset.sum_pos' (fun j _ ↦ (hx j).le) ⟨i, Finset.mem_univ _, hx i⟩

theorem normalizedGaussianWishart_posSemidef {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    (x : Sample (Fin a × I)) : (normalizedGaussianWishart x).PosSemidef := by
  have hP := gaussianProbeMatrix_posSemidef x
  have h : 0 ≤ (gaussianProbeMatrix x).trace.re := (Complex.nonneg_iff.mp hP.trace_nonneg).1
  rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr h) (Matrix.nonneg_iff_posSemidef.mpr hP)

theorem normalizedGaussianWishart_trace {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    (x : Sample (Fin a × I)) (hx : 0 < (gaussianProbeMatrix x).trace.re) :
    (normalizedGaussianWishart x).trace = 1 := by
  have hIm := (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef x).trace_nonneg).2
  rw [normalizedGaussianWishart, Matrix.trace_smul]
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul, inv_mul_cancel₀ hx.ne', Complex.one_re]
  · rw [Complex.real_smul, Complex.im_ofReal_mul, ← hIm, mul_zero, Complex.one_im]

/-- The exact negative-moment comparison used for the angular
remainder terms of the dimer inverse-square and inverse-cube bounds. -/
theorem gaussianWishartAngular_inverse_nat_le {I : Type*} [Fintype I] [DecidableEq I]
    {a b m : ℕ} (ha : 0 < a) (hb : m < b) (hI : 1 < Fintype.card I) :
    (∫⁻ z, ENNReal.ofReal (gaussianWishartAngular (I := I) (a := a) (b := b) z.1 z.2 ^ (-(m : ℝ)))
      ∂(law (Fin a × I)).prod (law (Fin b × I))) ≤
    ENNReal.ofReal ((Fintype.card I : ℝ) ^ (-(m : ℝ))) *
      ENNReal.ofReal (Real.Gamma ((b : ℝ) - m) * Real.Gamma (b * Fintype.card I : ℕ) /
        (Real.Gamma b * Real.Gamma ((b * Fintype.card I : ℕ) - (m : ℝ)))) := by
  let μ := law (Fin a × I)
  let ν := law (Fin b × I)
  let _ : Nonempty I := Fintype.card_pos_iff.mp (zero_lt_one.trans hI)
  let f (z : Sample (Fin a × I) × Sample (Fin b × I)) :=
    ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ (-(m : ℝ)))
  let K := ENNReal.ofReal ((Fintype.card I : ℝ) ^ (-(m : ℝ))) *
    ENNReal.ofReal (Real.Gamma ((b : ℝ) - m) * Real.Gamma (b * Fintype.card I : ℕ) /
      (Real.Gamma b * Real.Gamma ((b * Fintype.card I : ℕ) - (m : ℝ))))
  have hMat {k : ℕ} (i j : I) : Measurable (fun x : Sample (Fin k × I) ↦ gaussianProbeMatrix x i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hTrace {k : ℕ} : Measurable (fun x : Sample (Fin k × I) ↦ (gaussianProbeMatrix x).trace.re) := by
    simp only [Matrix.trace]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hMat i i)
  have hShape (i j : I) : Measurable (fun x : Sample (Fin a × I) ↦ normalizedGaussianWishart x i j) := by
    simp only [normalizedGaussianWishart, Matrix.smul_apply]
    exact hTrace.inv.smul (hMat i j)
  have hNum : Measurable (fun z : Sample (Fin a × I) × Sample (Fin b × I) ↦
      gaussianProbeTrace (normalizedGaussianWishart z.1) z.2) := by
    simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      Finset.measurable_fun_sum _ fun j _ ↦ ((hShape i j).comp measurable_fst).mul ((hMat j i).comp measurable_snd))
  have hDen : Measurable (fun z : Sample (Fin a × I) × Sample (Fin b × I) ↦
      gaussianProbeTrace (1 : Matrix I I ℂ) z.2) := by
    simp only [gaussianProbeTrace, Matrix.one_mul]
    exact hTrace.comp measurable_snd
  have hfm : Measurable f := ((measurable_const.mul (hNum.div hDen)).pow_const _).ennreal_ofReal
  change (∫⁻ z, f z ∂μ.prod ν) ≤ K
  rw [lintegral_prod f hfm.aemeasurable]
  have hConst : (∫⁻ _ : Sample (Fin a × I), K ∂μ) = K := by
    rw [lintegral_const, measure_univ, mul_one]
  refine (lintegral_mono_ae (g := fun _ ↦ K) ?_).trans_eq hConst
  filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := I) ha] with x hx
  let τ := normalizedGaussianWishart x
  have hτ := normalizedGaussianWishart_posSemidef x
  have ht := normalizedGaussianWishart_trace x hx
  have hProbe : Measurable (gaussianWishartNormalizedProbe (p := b) τ) :=
    (measurable_gaussianProbeTrace τ).div (measurable_gaussianProbeTrace 1)
  have hC (y : Sample (Fin b × I)) : 0 ≤ gaussianWishartNormalizedProbe τ y := by
    unfold gaussianWishartNormalizedProbe gaussianProbeTrace
    rw [Matrix.one_mul]
    exact div_nonneg (Complex.nonneg_iff.mp (hτ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef y))).1
      (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef y).trace_nonneg).1
  have hN (y : Sample (Fin b × I)) : f (x, y) =
      ENNReal.ofReal ((Fintype.card I : ℝ) ^ (-(m : ℝ))) *
      ENNReal.ofReal (gaussianWishartNormalizedProbe τ y ^ (-(m : ℝ))) := by
    unfold f gaussianWishartAngular
    rw [Real.mul_rpow (Nat.cast_nonneg _) (hC y), ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simp_rw [hN]
  rw [lintegral_const_mul _ (hProbe.pow_const _).ennreal_ofReal]
  exact mul_le_mul_of_nonneg_left (gaussianWishartNormalizedProbe_inverse_beta_le hb hI τ hτ ht) zero_le

end PEPSProofs.ReadoutBorn
