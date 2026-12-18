import PEPSProofs.ReadoutDeletionEightDimerDimensions

/-! Measurability and almost sure positivity of the native normalized
Wishart overlap, for use in the dimer remainder estimate. -/

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped ENNReal MatrixOrder ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

@[fun_prop]
theorem measurable_gaussianWishartAngular {I : Type*} [Fintype I] [DecidableEq I]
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

private theorem gaussianWishartTrace_positive_ae {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℕ} (hp : 0 < p) :
    ∀ᵐ x : Sample (Fin p × I) ∂law (Fin p × I), 0 < (gaussianProbeMatrix x).trace.re := by
  let D := Fintype.card I
  have hD : 0 < (D : ℝ) := by unfold D; exact_mod_cast Fintype.card_pos
  let ρ : Matrix I I ℂ := ((D : ℝ)⁻¹) • 1
  have hρ : ρ.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr hD.le) zero_le_one
  have ht : ρ.trace = 1 := by
    rw [show ρ = _ from rfl, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hD.ne', Complex.ofReal_one]
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos hp ρ hρ ht] with x hx
  simp only [ρ, gaussianProbeTrace, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at hx
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hD)).mp hx

/-- The angular overlap of the two independent normalized Gaussian
Wishart matrices is positive almost surely. -/
theorem gaussianWishartAngular_ae_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z : Sample (Fin a × I) × Sample (Fin b × I) ∂(law (Fin a × I)).prod (law (Fin b × I)),
      0 < gaussianWishartAngular z.1 z.2 := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_gaussianWishartAngular)]
  filter_upwards [gaussianWishartTrace_positive_ae (I := I) ha] with x hx
  have hPSD := gaussianProbeMatrix_posSemidef x
  have hNorm : (normalizedGaussianWishart x).PosSemidef := by
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr hx.le) (Matrix.nonneg_iff_posSemidef.mpr hPSD)
  have hTrace : (normalizedGaussianWishart x).trace = 1 := by
    rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, inv_mul_cancel₀ hx.ne', Complex.one_re]
    · rw [Complex.im_ofReal_mul, ← (Complex.nonneg_iff.mp hPSD.trace_nonneg).2, mul_zero, Complex.one_im]
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos hb _ hNorm hTrace,
    gaussianWishartTrace_positive_ae (I := I) hb] with y hy hTr
  unfold gaussianWishartAngular gaussianWishartNormalizedProbe
  rw [show gaussianProbeTrace 1 y = (gaussianProbeMatrix y).trace.re by simp [gaussianProbeTrace]]
  exact mul_pos (by exact_mod_cast Fintype.card_pos) (div_pos hy hTr)

end PEPSProofs.ReadoutBorn
