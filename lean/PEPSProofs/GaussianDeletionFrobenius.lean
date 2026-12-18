import PEPSProofs.GaussianDeletionFrobeniusMoment
import PEPSProofs.ReadoutDeletionNearHalfHolder
import Mathlib.Analysis.Matrix.Normed

/-! First-moment scalar and logarithmic Gaussian readout bounds in the
Frobenius norm of the difference of the input density matrices. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}

private theorem deletion_diagonal_frobenius_bound (hp : 1 < p) (B : I × I → ℂ)
    (hTr : ∑ i, B (i, i) = 0) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) :
    let f := fun g : Sample (Fin p × I) ↦ ‖deletionScalarQuadratic B g‖ / deletionTraceReadout w g
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) / (p - 1)) * Real.sqrt (∑ j : I × I, Complex.normSq (B j)) := by
  intro f
  let μ := law (Fin p × I)
  let z (g : Sample (Fin p × I)) := (deletionTraceReadout w g)⁻¹
  let y (g : Sample (Fin p × I)) := ‖deletionScalarQuadratic B g‖
  let k := (p : ℝ) / (p - 1)
  let A := ∑ j : I × I, Complex.normSq (B j)
  have hk : 0 ≤ k := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp'.le)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (B j)
  have hz (g : Sample (Fin p × I)) : 0 ≤ z g := by
    unfold z
    rw [deletionTraceReadout_eq_column_average]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (by unfold deletionColumnReadout; positivity))
  have hCoord (j : Fin p × I) : Measurable (coordinate j : Sample (Fin p × I) → ℂ) := by
    change Measurable (fun g ↦ coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  have hzMeas : Measurable z := by
    simp only [z, deletionTraceReadout, norm_coordinate_sq]
    fun_prop
  have hyMeas : Measurable y := by
    simp only [y, deletionScalarQuadratic, deletionRawQuadratic]
    fun_prop
  let a (g : Sample (Fin p × I)) := y g * Real.sqrt (z g)
  let b (g : Sample (Fin p × I)) := Real.sqrt (z g)
  have ha₀ (g : Sample (Fin p × I)) : 0 ≤ a g := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hb₀ (g : Sample (Fin p × I)) : 0 ≤ b g := Real.sqrt_nonneg _
  have ha : Measurable a := hyMeas.mul hzMeas.sqrt
  have hb : Measurable b := hzMeas.sqrt
  have hLegA (g : Sample (Fin p × I)) : a g ^ 2 = Complex.normSq (deletionScalarQuadratic B g) * z g := by
    simp only [a, mul_pow, Real.sq_sqrt (hz g), y, Complex.normSq_eq_norm_sq]
  have hLegB (g : Sample (Fin p × I)) : b g ^ 2 = z g := Real.sq_sqrt (hz g)
  have hAB (g : Sample (Fin p × I)) : a g * b g = f g := by
    change (y g * Real.sqrt (z g)) * Real.sqrt (z g) = y g / deletionTraceReadout w g
    simp only [mul_assoc, ← pow_two, Real.sq_sqrt (hz g), div_eq_mul_inv, z]
  have hHolder := ReadoutBorn.readout_nearHalf_leafHolder μ
    (fun g ↦ ENNReal.ofReal (a g)) (fun g ↦ ENNReal.ofReal (b g))
    ha.ennreal_ofReal hb.ennreal_ofReal
  simp_rw [← ENNReal.ofReal_mul (ha₀ _), hAB, ← ENNReal.ofReal_pow (ha₀ _),
    ← ENNReal.ofReal_pow (hb₀ _), hLegA, hLegB] at hHolder
  have hAInt : (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic B g) * z g) ∂μ) ≤
      ENNReal.ofReal (k * A) := deletion_scalar_inverse_first hp B hTr w hw hSum
  have hBInt : (∫⁻ g, ENNReal.ofReal (z g) ∂μ) ≤ ENNReal.ofReal k :=
    deletion_trace_inverse_first hp w hw hSum
  apply deletion_integrable_and_integral_le (hyMeas.mul hzMeas)
    (fun g ↦ mul_nonneg (norm_nonneg _) (hz g)) (mul_nonneg hk (Real.sqrt_nonneg _))
  refine hHolder.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow hAInt (by norm_num : 0 ≤ (1 / 2 : ℝ)))
    (ENNReal.rpow_le_rpow hBInt (by norm_num : 0 ≤ (1 / 2 : ℝ)))).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hk hA) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hk (by norm_num), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.sqrt_mul hk, mul_right_comm, ← pow_two, Real.sq_sqrt hk]

private theorem deletion_frobenius_norm_eq (B : Matrix I I ℂ) :
    Real.sqrt (∑ j : I × I, Complex.normSq (B j.2 j.1)) = ‖B‖ := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Complex.normSq_eq_norm_sq, Real.rpow_two]

/-- An arbitrary trace-zero insertion divided by the Gaussian readout of
a density. The two readouts use the same Gaussian sample. -/
theorem deletion_scalar_density_frobenius_bound (hp : 1 < p) (B T : Matrix I I ℂ)
    (hB : B.trace = 0) (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    let f := fun g : Sample (Fin p × I) ↦ |gaussianProbeTrace B g| / gaussianProbeTrace T g
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) / (p - 1)) * ‖B‖ := by
  intro f
  let U := hT.isHermitian.eigenvectorUnitary
  let V := (U : Matrix I I ℂ)
  let w := hT.isHermitian.eigenvalues
  let B' := Vᴴ * B * V
  let D := Matrix.diagonal fun i => (w i : ℂ)
  let μ := law (Fin p × I)
  let R := gaussianRotateRows p U
  let a := fun g : Sample (Fin p × I) =>
    ‖(B' * gaussianProbeMatrix g).trace‖ / gaussianProbeTrace D g
  let b := fun g : Sample (Fin p × I) => |gaussianProbeTrace B' g| / gaussianProbeTrace D g
  have hD : Vᴴ * T * V = D := by
    have h := hT.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hw : ∀ i, 0 ≤ w i := hT.eigenvalues_nonneg
  have hSum : ∑ i, w i = 1 := by
    have h : T.trace.re = ∑ i, ((w i : ℂ)).re := by
      rw [← Complex.re_sum]
      exact congrArg Complex.re hT.isHermitian.trace_eq_sum_eigenvalues
    rw [hTrace, Complex.one_re] at h
    simpa only [Complex.ofReal_re] using h.symm
  have hB' : ∑ i, B' i i = 0 := by
    change B'.trace = 0
    unfold B'
    rw [Matrix.trace_mul_cycle, show V * Vᴴ = 1 from Unitary.coe_mul_star_self U,
      Matrix.one_mul, hB]
  have hDiag := deletion_diagonal_frobenius_bound hp (fun j => B' j.2 j.1) hB' w hw hSum
  simp only [deletionScalarQuadratic_eq_trace_probe, deletionTraceReadout_eq_probe] at hDiag
  change Integrable a μ ∧ _ at hDiag
  have hDPos : ∀ᵐ g ∂μ, 0 < gaussianProbeTrace D g := by
    simpa only [D, deletionTraceReadout_eq_probe] using
      deletion_trace_readout_ae_pos (R := Fin p) w hw hSum (by simpa using zero_lt_one.trans hp)
  have hbMeas : Measurable b := by
    unfold b
    simp only [← Real.norm_eq_abs]
    fun_prop
  have hb₀ : ∀ᵐ g ∂μ, 0 ≤ b g := by
    filter_upwards [hDPos] with g hg
    exact div_nonneg (abs_nonneg _) hg.le
  have hbLe : ∀ᵐ g ∂μ, b g ≤ a g := by
    filter_upwards [hDPos] with g hg
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hg.le
  have hbInt : Integrable b μ := hDiag.1.mono_nonneg hbMeas.aestronglyMeasurable hb₀ hbLe
  have hRotate (g : Sample (Fin p × I)) : b (R g) = f g := by
    have hDen : gaussianProbeTrace D (R g) = gaussianProbeTrace T g := by
      rw [← hD]
      exact gaussianProbeTrace_conjugate U T g
    simp only [b, f, hDen, show gaussianProbeTrace B' (R g) = _ from gaussianProbeTrace_conjugate U B g]
  have hRotation := gaussianRotateRows_measurePreserving p U
  have hMap : Integrable b (Measure.map R μ) := by rw [hRotation.map_eq]; exact hbInt
  have hComp : Integrable (fun g => b (R g)) μ :=
    (integrable_map_measure hMap.aestronglyMeasurable hRotation.aemeasurable).mp hMap
  refine ⟨by simpa only [hRotate] using hComp, ?_⟩
  calc
    _ = ∫ g, b (R g) ∂μ := by simp only [hRotate, μ]
    _ = ∫ g, b g ∂μ := by
      have h := integral_map hRotation.aemeasurable hMap.aestronglyMeasurable
      rw [hRotation.map_eq] at h
      exact h.symm
    _ ≤ ∫ g, a g ∂μ := integral_mono_ae hbInt hDiag.1 hbLe
    _ ≤ _ := by
      refine hDiag.2.trans_eq ?_
      change ((p : ℝ) / (p - 1)) * Real.sqrt
        (∑ j : I × I, Complex.normSq ((Vᴴ * B * V) j.2 j.1)) = _
      rw [deletion_unitary_conj_frobenius_sq U B, deletion_frobenius_norm_eq B]

omit [DecidableEq I] in
private theorem gaussianProbeTrace_sub_input (ρ σ : Matrix I I ℂ) (g : Sample (Fin p × I)) :
    gaussianProbeTrace (σ - ρ) g = gaussianProbeTrace σ g - gaussianProbeTrace ρ g := by
  simp only [gaussianProbeTrace, sub_mul, Matrix.trace_sub, Complex.sub_re]

/-- Gaussian relative readout of two densities bounded by their Frobenius distance. -/
theorem gaussianProbe_relative_frobenius (hp : 1 < p) (ρ σ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (_hσ : σ.PosSemidef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    let f := fun g : Sample (Fin p × I) ↦ |gaussianProbeTrace σ g / gaussianProbeTrace ρ g - 1|
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) / (p - 1)) * ‖σ - ρ‖ := by
  intro f
  have hTrace : (σ - ρ).trace = 0 := by rw [Matrix.trace_sub, htσ, htρ, sub_self]
  have hBound := deletion_scalar_density_frobenius_bound hp (σ - ρ) ρ hTrace hρ htρ
  have hEq : (fun g : Sample (Fin p × I) ↦ |gaussianProbeTrace (σ - ρ) g| / gaussianProbeTrace ρ g)
      =ᵐ[law (Fin p × I)] f := by
    filter_upwards [gaussianProbeTrace_ae_pos hp ρ hρ htρ] with g hg
    rw [gaussianProbeTrace_sub_input]
    calc
      _ = |(gaussianProbeTrace σ g - gaussianProbeTrace ρ g) / gaussianProbeTrace ρ g| := by
        rw [abs_div, abs_of_pos hg]
      _ = f g := by simp only [f, sub_div, div_self hg.ne']
  exact ⟨hBound.1.congr hEq, (integral_congr_ae hEq).symm.trans_le hBound.2⟩

/-- The mean absolute log-readout difference of density matrices is bounded
by their Frobenius distance times the one-column inverse first moment. -/
theorem gaussianProbe_relative_log_frobenius (hp : 1 < p) (ρ σ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    let f := fun g : Sample (Fin p × I) ↦ |Real.log (gaussianProbeTrace σ g) - Real.log (gaussianProbeTrace ρ g)|
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) / (p - 1)) * ‖σ - ρ‖ := by
  have hTrace : (σ - ρ).trace = 0 := by rw [Matrix.trace_sub, htσ, htρ, sub_self]
  have hρBound := deletion_scalar_density_frobenius_bound hp (σ - ρ) ρ hTrace hρ htρ
  have hσBound := deletion_scalar_density_frobenius_bound hp (σ - ρ) σ hTrace hσ htσ
  exact abs_log_sub_integrable_and_bounded_of_endpoint_bounds (law (Fin p × I))
    (gaussianProbeTrace ρ) (gaussianProbeTrace σ) (fun g ↦ |gaussianProbeTrace (σ - ρ) g|) _
    (measurable_gaussianProbeTrace ρ).aemeasurable (measurable_gaussianProbeTrace σ).aemeasurable
    (gaussianProbeTrace_ae_pos hp ρ hρ htρ)
    (gaussianProbeTrace_ae_pos hp σ hσ htσ)
    (ae_of_all _ fun g ↦ by rw [gaussianProbeTrace_sub_input])
    hρBound.1 hσBound.1 hρBound.2 hσBound.2

end PEPSProofs
