import PEPSProofs.ReadoutDeletionNearHalfSingleMoments
import PEPSProofs.CheckerboardSignedRootRay

/-! The mixed inverse mass for the two root denominators in fd:eq:checker6signed. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {p k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem cbSigned_inverse_square [DecidableEq I] {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g ν (law (Fin k × I))) (hk : 2 < k) (M : Matrix I I ℂ)
    (hM : M.PosSemidef) (htr : M.trace = 1) :
    let z := gaussianProbeTrace M ∘ g
    Integrable (fun ω ↦ (z ω)⁻¹ ^ 2) ν ∧
      (∫ ω, (z ω)⁻¹ ^ 2 ∂ν) ≤ readoutGammaSecond k := by
  intro z
  let F (v : Sample (Fin k × I)) := (gaussianProbeTrace M v)⁻¹ ^ 2
  have hf : Measurable F := ((measurable_gaussianProbeTrace M).inv).pow_const _
  have hp : 0 < k := by omega
  have hb := gaussianProbeTrace_inverse_integral_power hp M hM htr 2
    (ENNReal.ofReal (readoutGammaSecond k)) (by
      simpa only [Nat.cast_ofNat] using (gaussianColumn_inverse_second_lintegral hk).le)
  have hkr : (2 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 ≤ readoutGammaSecond k := by
    have h₁ : 0 < (k : ℝ) - 1 := by linarith
    have h₂ : 0 < (k : ℝ) - 2 := by linarith
    unfold readoutGammaSecond
    positivity
  apply deletion_integrable_and_integral_le (hf.comp hg.measurable) (fun _ ↦ sq_nonneg _) hc
  simp only [Function.comp_apply]
  rw [hg.lintegral_comp hf.ennreal_ofReal]
  simpa only [F, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast, inv_pow] using hb

/-- No independence of the two samples is assumed. -/
theorem cbSigned_inverse_mass [DecidableEq I] {k₀ : ℕ}
    {g : Ω → Sample (Fin k × I)} {g₀ : Ω → Sample (Fin k₀ × I)}
    (hg : MeasurePreserving g ν (law (Fin k × I)))
    (hg₀ : MeasurePreserving g₀ ν (law (Fin k₀ × I)))
    (hk : 2 < k) (hk₀ : 2 < k₀)
    (M M₀ : Matrix I I ℂ) (hM : M.PosSemidef) (hM₀ : M₀.PosSemidef)
    (ht : M.trace = 1) (ht₀ : M₀.trace = 1) :
    let z := gaussianProbeTrace M ∘ g
    let z₀ := gaussianProbeTrace M₀ ∘ g₀
    (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂ν) ≠ ∞ ∧
      (∫ ω, (z ω * z₀ ω)⁻¹ ∂ν) ≤ Real.sqrt (readoutGammaSecond k * readoutGammaSecond k₀) := by
  intro z z₀
  let f (ω : Ω) := (z ω)⁻¹
  let b (ω : Ω) := (z₀ ω)⁻¹
  obtain ⟨hfi, hfb⟩ := cbSigned_inverse_square hg hk M hM ht
  obtain ⟨hbi, hbb⟩ := cbSigned_inverse_square hg₀ hk₀ M₀ hM₀ ht₀
  have hf : Measurable f := ((measurable_gaussianProbeTrace M).comp hg.measurable).inv
  have hb : Measurable b := ((measurable_gaussianProbeTrace M₀).comp hg₀.measurable).inv
  have hfp : ∀ᵐ ω ∂ν, 0 ≤ f ω := (hg.quasiMeasurePreserving.ae
    (gaussianProbeTrace_ae_pos_of_pos (by omega : 0 < k) M hM ht)).mono fun _ h ↦ inv_nonneg.mpr h.le
  have hbp : ∀ᵐ ω ∂ν, 0 ≤ b ω := (hg₀.quasiMeasurePreserving.ae
    (gaussianProbeTrace_ae_pos_of_pos (by omega : 0 < k₀) M₀ hM₀ ht₀)).mono fun _ h ↦ inv_nonneg.mpr h.le
  have hfl : MemLp f 2 ν := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi
  have hbl : MemLp b 2 ν := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr hbi
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hfp hbp
    (by simpa only [ENNReal.ofReal_ofNat] using hfl) (by simpa only [ENNReal.ofReal_ofNat] using hbl)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  simp only [mul_inv]
  have hn : ∀ᵐ ω ∂ν, 0 ≤ f ω * b ω := (hfp.and hbp).mono fun _ h ↦ mul_nonneg h.1 h.2
  refine ⟨((hasFiniteIntegral_iff_ofReal hn).mp (hfl.integrable_mul hbl).hasFiniteIntegral).ne,
    hCS.trans ?_⟩
  have hc := (integral_nonneg (μ := ν) (fun ω ↦ sq_nonneg (f ω))).trans hfb
  rw [Real.sqrt_mul hc]
  exact mul_le_mul (Real.sqrt_le_sqrt hfb) (Real.sqrt_le_sqrt hbb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem cbSigned_reference_integrable [NeZero k] {g : Ω → Sample (Fin k × I)}
    (hg : MeasurePreserving g ν (law (Fin k × I)))
    (A : Matrix I I ℂ) (hA : A.trace = 1) :
    Integrable (fun ω ↦ (deletionRowOutput A (g ω)).trace.re) ν := by
  refine hg.integrable_comp_of_integrable (show Integrable (fun v ↦ (deletionRowOutput A v).trace.re)
    (law (Fin k × I)) from ?_)
  by_contra h
  have he := cbSigned_row_mean (k := k) A
  rw [integral_undef h, hA, Complex.one_re] at he
  exact zero_ne_one he

variable [DecidableEq I] {D k₀ : ℕ} [NeZero k]
  [IsProbabilityMeasure ν]
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  (es : List (FrontierHaar.Endpoint D)) {W : Ξ → FrontierHaar.BoundarySample es}
  {g : Ω → Sample (Fin k × I)} {g₀ : Ω → Sample (Fin k₀ × I)}

open FrontierHaar (BoundaryIndex)

/-- Both denominator masses are now discharged from the normalized inputs.
The remaining integrability input is for the original signed quotient. -/
theorem cbSigned_probe_bound (hW : MeasurePreserving W ρ (FrontierHaar.boundaryHaar es))
    (hg : MeasurePreserving g ν (law (Fin k × I)))
    (hg₀ : MeasurePreserving g₀ ν (law (Fin k₀ × I)))
    (hk : 4 ≤ k) (hk₀ : 2 < k₀)
    (M M₀ M' : Matrix I I ℂ) (hM : M.PosSemidef) (hM₀ : M₀.PosSemidef) (hM' : M'.PosSemidef)
    (ht : M.trace = 1) (ht₀ : M₀.trace = 1) (ht' : M'.trace = 1)
    (r : Fin p) (hRay : CbSignedRay ν r g (gaussianProbeTrace M ∘ g)
      (gaussianProbeTrace M₀ ∘ g₀) (gaussianProbeTrace M' ∘ g))
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (hA : (partialTraceRight A).IsHermitian) (htr : A.trace = 0) (hB : B.PosSemidef)
    (htrB : B.trace = 1)
    (hRef : ∀ ω, gaussianProbeTrace M' (g ω) = (deletionRowOutput (partialTraceRight B) (g ω)).trace.re)
    {n : Ξ × Ω → ℝ} (hmn : Measurable n)
    (hn : ∀ q, n q = cbSigned_numerator es (partialTraceRight A) A B (W q.1) (g q.2)) :
    let z := gaussianProbeTrace M ∘ g
    let z₀ := gaussianProbeTrace M₀ ∘ g₀
    let z' := gaussianProbeTrace M' ∘ g
    Integrable (fun q ↦ n q / (z q.2 * z₀ q.2 * z' q.2)) (ρ.prod ν) →
      |∫ q, n q / (z q.2 * z₀ q.2 * z' q.2) ∂ρ.prod ν| ≤
        cbSigned_price es k (partialTraceRight A) A * (373 / 100) *
          Real.sqrt (readoutGammaSecond k * readoutGammaSecond k₀) := by
  intro z z₀ z' hi
  have hPos : ∀ᵐ ω ∂ν, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω :=
    (hg.quasiMeasurePreserving.ae (gaussianProbeTrace_ae_pos_of_pos (by omega : 0 < k) M hM ht)).and
      ((hg₀.quasiMeasurePreserving.ae (gaussianProbeTrace_ae_pos_of_pos (by omega : 0 < k₀) M₀ hM₀ ht₀)).and
        (hg.quasiMeasurePreserving.ae (gaussianProbeTrace_ae_pos_of_pos (by omega : 0 < k) M' hM' ht')))
  have hz' : Integrable z' ν := by
    have he : z' = fun ω ↦ (deletionRowOutput (partialTraceRight B) (g ω)).trace.re := funext hRef
    rw [he]
    exact cbSigned_reference_integrable hg _ (by rw [trace_partialTraceRight, htrB])
  obtain ⟨hf, hb⟩ := cbSigned_inverse_mass hg hg₀ (by omega) hk₀ M M₀ hM hM₀ ht ht₀
  have hz : Measurable z := (measurable_gaussianProbeTrace M).comp hg.measurable
  have hz₀ : Measurable z₀ := (measurable_gaussianProbeTrace M₀).comp hg₀.measurable
  have hm : Measurable z' := (measurable_gaussianProbeTrace M').comp hg.measurable
  exact (cbSigned_block_inverse es hW hk r hmn hz hz₀ hm hz' hPos hi hf A B hA htr hB g
    hRef hn hRay).trans (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (cbSigned_price_nonneg es _ _) (by norm_num)))

end PEPSProofs.ReadoutBorn
