import PEPSProofs.ReadoutDeletionNearHalfGamma
import PEPSProofs.ReadoutClosedRows
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Apply the exact column moments to a general normalized positive
cavity and interpolate to the core exponent. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem gaussianColumn_mixture_inverse_integral_power
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (w : J → ℝ) {p : ℕ} (hp : 0 < p) (Y : J → Ω → Sample (Fin p))
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hlaw : ∀ j, MeasurePreserving (Y j) μ (law (Fin p))) (m : ℕ) (K : ℝ≥0∞)
    (hColumn : (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-(m : ℝ))) ∂law (Fin p)) ≤ K) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, w j * gaussianColumnMean (Y j x)) ^ (-(m : ℝ))) ∂μ) ≤ K := by
  let f (x : Sample (Fin p)) := ENNReal.ofReal (gaussianColumnMean x ^ (-(m : ℝ)))
  have hm : Measurable (gaussianColumnMean : Sample (Fin p) → ℝ) := by
    unfold gaussianColumnMean gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  have hf : Measurable f := (hm.pow_const _).ennreal_ofReal
  have hPos' : ∀ᵐ x ∂law (Fin p), 0 < gaussianColumnMean x := by
    filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
    exact div_pos hx (by exact_mod_cast hp)
  have hPos : ∀ᵐ x ∂μ, ∀ j, 0 < gaussianColumnMean (Y j x) := by
    rw [ae_all_iff]
    intro j
    exact (hlaw j).quasiMeasurePreserving.ae hPos'
  calc
    _ ≤ ∫⁻ x, ∑ j, ENNReal.ofReal (w j) * f (Y j x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with x hx
      have hJ :
          (∑ j, w j * gaussianColumnMean (Y j x)) ^ (-(m : ℝ)) ≤
            ∑ j, w j * gaussianColumnMean (Y j x) ^ (-(m : ℝ)) := by
        simpa only [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] using
          Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w (fun j ↦ gaussianColumnMean (Y j x))
            (fun j _ ↦ hw j) hsum (fun j _ ↦ hx j) (-(m : ℤ))
      refine (ENNReal.ofReal_le_ofReal hJ).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hw j) (Real.rpow_nonneg (hx j).le _))]
      exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_mul (hw j)
    _ = ∑ j, ENNReal.ofReal (w j) * ∫⁻ x, f x ∂law (Fin p) := by
      have hj (j : J) : Measurable (fun x ↦ ENNReal.ofReal (w j) * f (Y j x)) :=
        measurable_const.mul (hf.comp (hlaw j).measurable)
      rw [lintegral_finsetSum Finset.univ (fun j _ ↦ hj j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hY : Measurable (fun x ↦ f (Y j x)) := hf.comp (hlaw j).measurable
      rw [lintegral_const_mul _ hY, (hlaw j).lintegral_comp hf]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j), hsum, ENNReal.ofReal_one, one_mul]
      exact hColumn

/-- A positive trace-one Gaussian probe is no worse than a single
normalized column at any integer inverse exponent. -/
theorem gaussianProbeTrace_inverse_integral_power {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 0 < p) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (h_trace : τ.trace = 1)
    (m : ℕ) (K : ℝ≥0∞)
    (hColumn : (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-(m : ℝ))) ∂law (Fin p)) ≤ K) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace (p := p) τ x ^ (-(m : ℝ))) ∂law (Fin p × I)) ≤ K := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  let μ := law (Fin p × I)
  let R := gaussianRotateRows p U
  have hD : (U : Matrix I I ℂ)ᴴ * τ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hsum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [h_trace, Complex.re_sum, w] using h.symm
  let Y (i : I) (x : Sample (Fin p × I)) := gaussianArrayColumns (R x) i
  have hY (i : I) : MeasurePreserving (Y i) μ (law (Fin p)) := by
    have he : MeasurePreserving (fun x : I → Sample (Fin p) ↦ x i) (gaussianColumnsLaw I p) (law (Fin p)) :=
      measurePreserving_eval _ i
    exact he.comp ((gaussianArrayColumns_measurePreserving p).comp (gaussianRotateRows_measurePreserving p U))
  have hEq (x : Sample (Fin p × I)) : gaussianProbeTrace τ x = ∑ i, w i * gaussianColumnMean (Y i x) := by
    rw [← gaussianProbeTrace_conjugate U τ x, hD, gaussianProbeTrace_diagonal]
    rfl
  simpa only [hEq] using gaussianColumn_mixture_inverse_integral_power μ w hp Y
    hτ.eigenvalues_nonneg hsum hY m K hColumn

theorem readout_inverse_core_interpolation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hfm : Measurable f) (K₂ K₃ : ℝ≥0∞)
    (h₂ : (∫⁻ x, ENNReal.ofReal (f x ^ (-2 : ℝ)) ∂μ) ≤ K₂)
    (h₃ : (∫⁻ x, ENNReal.ofReal (f x ^ (-3 : ℝ)) ∂μ) ≤ K₃)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x ^ (-(8 / 3) : ℝ)) ∂μ) ≤ K₂ ^ (1 / 3 : ℝ) * K₃ ^ (2 / 3 : ℝ) := by
  let a (x : Ω) := ENNReal.ofReal (f x ^ (-2 : ℝ))
  let b (x : Ω) := ENNReal.ofReal (f x ^ (-3 : ℝ))
  have ha : Measurable a := (hfm.pow_const _).ennreal_ofReal
  have hb : Measurable b := (hfm.pow_const _).ennreal_ofReal
  have hEq : (fun x ↦ ENNReal.ofReal (f x ^ (-(8 / 3) : ℝ))) =ᵐ[μ]
      (fun x ↦ a x ^ (1 / 3 : ℝ) * b x ^ (2 / 3 : ℝ)) := by
    filter_upwards [hf] with x hx
    dsimp only [a, b]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hx _) _),
      ← Real.rpow_mul hx, ← Real.rpow_mul hx]
    rcases hx.eq_or_lt with hZero | hPos
    · rw [← hZero]; norm_num
    · rw [← Real.rpow_add hPos]
      congr 2
      norm_num
  rw [lintegral_congr_ae hEq]
  refine (ENNReal.lintegral_mul_norm_pow_le ha.aemeasurable hb.aemeasurable
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num)) (ENNReal.rpow_le_rpow h₃ (by norm_num))

end PEPSProofs.ReadoutBorn
