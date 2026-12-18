import PEPSProofs.CheckerboardSignedSpectralPrice

/-! The fixed-angle signed estimate after integration over the spectator basis. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn


variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem cbSigned_tilt_integrable {n z z₀ z' : Ω → ℝ} (hmn : Measurable n)
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂ν, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hInt : Integrable (fun ω ↦ n ω / (z ω * z₀ ω * z' ω)) ν)
    {s u t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Integrable (fun ω ↦ n ω * Real.exp (-(t * checkerboardLaplaceRayReadout z z₀ z' s u ω))) ν := by
  let a := t * s
  let b := t * (1 - s) * u
  let c := t * (1 - s) * (1 - u)
  have ha : 0 < a := mul_pos ht hs.1
  have hb : 0 < b := mul_pos (mul_pos ht (sub_pos.mpr hs.2)) hu.1
  have hc : 0 < c := mul_pos (mul_pos ht (sub_pos.mpr hs.2)) (sub_pos.mpr hu.2)
  apply (hInt.div_const (a * b * c)).mono
  · unfold checkerboardLaplaceRayReadout
    fun_prop
  filter_upwards [hPos] with ω hω
  obtain ⟨hr, hr₀, hr'⟩ := hω
  let Y := checkerboardLaplaceRayReadout z z₀ z' s u ω
  have he : t * Y = a * z ω + b * z₀ ω + c * z' ω := by
    unfold Y checkerboardLaplaceRayReadout a b c
    ring
  have hle (r : ℝ) : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hprod : z ω * z₀ ω * z' ω * (a * b * c) ≤ Real.exp (t * Y) := by
    rw [he, Real.exp_add, Real.exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (mul_le_mul (hle (a * z ω)) (hle (b * z₀ ω)) (by positivity) (Real.exp_nonneg _))
      (hle (c * z' ω)) (by positivity) (by positivity))
    ring
  change ‖n ω * Real.exp (-(t * Y))‖ ≤ ‖n ω / (z ω * z₀ ω * z' ω) / (a * b * c)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    ← div_eq_mul_inv, div_div, abs_div, abs_of_pos (by positivity : 0 < z ω * z₀ ω * z' ω * (a * b * c))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod

open scoped NNReal
open FrontierHaar (BoundaryIndex BoundarySample BoundaryDirection boundaryHaar boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D p k : ℕ} [NeZero k]
variable (es : List (FrontierHaar.Endpoint D))

variable [IsProbabilityMeasure ν] {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
  [IsProbabilityMeasure ρ] {W : Ξ → BoundarySample es}
  {R : Ω → Sample (Fin k × (I × Fin p))} {Y : Ω → ℝ}

theorem cbSigned_haar_tilt (hW : MeasurePreserving W ρ (boundaryHaar es))
    (w : Fin p → I → ℝ) (hw : ∀ v i, 0 ≤ w v i)
    (hR : MeasurePreserving R ν (law (Fin k × (I × Fin p))))
    (hY : ∀ ω, Y ω = checkerboardGaussianRayReadout (fun q ↦ w q.2.2 q.2.1) (R ω))
    (s : Fin p) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (hB : B.PosSemidef)
    {n : Ξ × Ω → ℝ}
    (hn : ∀ q, n q = cbSigned_numerator es Δ A B (W q.1) (checkerboardSignedSpectralBlock s (R q.2)))
    {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun q ↦ n q * Real.exp (-(t * Y q.2))) (ρ.prod ν)) :
    let e (q : Fin k × (I × Fin p)) := w q.2.2 q.2.1
    let Z := checkerboardGaussianRayNormalizer e
    let b := checkerboardRayWhitenedTrace (w s) (fun i ↦ (partialTraceRight B i i).re)
    |∫ q, n q * Real.exp (-(t * Y q.2)) ∂ρ.prod ν| ≤ cbSigned_price es k Δ A *
      Real.sqrt ((-t * deriv Z t / Z t) ^ 2 + 4) * (Z t * b t) := by
  intro e Z b
  let u (q : I × Fin p) : ℝ≥0 := ⟨t * w q.2 q.1, mul_nonneg ht (hw _ _)⟩
  let F := checkerboardSignedSpectralCubic (k := k) es u s Δ A B
  obtain ⟨hF, hbound⟩ := cbSigned_spectral_price (k := k) es w hw s Δ hΔ htrace A B hB ht
  have hmaps : AEStronglyMeasurable F (Measure.map W ρ) := hW.map_eq.symm ▸ hF.aestronglyMeasurable
  have hmaps' := integral_map hW.aemeasurable hmaps
  rw [hW.map_eq] at hmaps'
  have hreal : (∫ ξ, (F (W ξ)).re ∂ρ) = (∫ U, F U ∂boundaryHaar es).re := by
    rw [hmaps']
    exact integral_re (hW.integrable_comp_of_integrable hF)
  have hinner (ξ : Ξ) : (∫ ω, n (ξ, ω) * Real.exp (-(t * Y ω)) ∂ν) = Z t * (F (W ξ)).re := by
    simp_rw [hn]
    exact cbSigned_numerator_tilt es w hw hR hY s Δ A B (W ξ) ht
  rw [integral_prod _ hi]
  simp_rw [hinner]
  rw [integral_const_mul, hreal]
  exact hbound

set_option maxHeartbeats 800000 in
/-- Joint Gaussian–Haar signed estimate. Spectral data may depend on
the two angles, while the squared projection stays fixed. -/
theorem cbSigned_haar_inverse (I : Type*) [Fintype I] [DecidableEq I]
    (hW : MeasurePreserving W ρ (boundaryHaar es)) (hk : 4 ≤ k)
    (r : Fin p) {n : Ξ × Ω → ℝ} {z z₀ z' : Ω → ℝ} (hmn : Measurable n)
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z') (hz' : Integrable z' ν)
    (hPos : ∀ᵐ ω ∂ν, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hInt : Integrable (fun q ↦ n q / (z q.2 * z₀ q.2 * z' q.2)) (ρ.prod ν))
    (hMass : (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂ν) ≠ ∞)
    {K : ℝ} (hK : 0 ≤ K)
    (hRay : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      let Y := checkerboardLaplaceRayReadout z z₀ z' s u
      ∃ (w : Fin p → I → ℝ) (R : Ω → Sample (Fin k × (I × Fin p))) (Δ : Matrix I I ℂ)
          (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ),
        (∀ v i, 0 ≤ w v i) ∧ (∃ i, 0 < w r i) ∧
        MeasurePreserving R ν (law (Fin k × (I × Fin p))) ∧
        (∀ ω, Y ω = checkerboardGaussianRayReadout (fun q ↦ w q.2.2 q.2.1) (R ω)) ∧
        Δ.IsHermitian ∧ Δ.trace = 0 ∧ B.PosSemidef ∧ cbSigned_price es k Δ A = K ∧
        (∀ ω, z' ω = (deletionRowOutput (partialTraceRight B)
          (checkerboardSignedSpectralBlock r (R ω))).trace.re) ∧
        (∀ q, n q = cbSigned_numerator es Δ A B (W q.1) (checkerboardSignedSpectralBlock r (R q.2)))) :
    |∫ q, n q / (z q.2 * z₀ q.2 * z' q.2) ∂ρ.prod ν| ≤
      K * (373 / 100) * ∫ ω, (z ω * z₀ ω)⁻¹ ∂ν := by
  let J := Fin k × (I × Fin p)
  have hp : MeasurePreserving (@Prod.snd Ξ Ω) (ρ.prod ν) ν := measurePreserving_snd
  have hPos' : ∀ᵐ q ∂ρ.prod ν, 0 < z q.2 ∧ 0 < z₀ q.2 ∧ 0 < z' q.2 := hp.quasiMeasurePreserving.ae hPos
  have hf : Measurable (fun ω ↦ ENNReal.ofReal ((z ω * z₀ ω)⁻¹)) := by fun_prop
  have ht := (hp.lintegral_comp hf).trans_ne hMass
  have h := cbSigned_radial_inverse (μ := ρ.prod ν) I J hk hK hmn (hmz.comp hp.measurable)
    (hmz₀.comp hp.measurable) (hmz'.comp hp.measurable) (hp.integrable_comp_of_integrable hz') hPos' hInt ht
  suffices hh : |∫ q, n q / (z q.2 * z₀ q.2 * z' q.2) ∂ρ.prod ν| ≤
      K * (373 / 100) * ∫ q, (z q.2 * z₀ q.2)⁻¹ ∂ρ.prod ν by
    simpa only [integral_fun_snd (fun ω ↦ (z ω * z₀ ω)⁻¹), probReal_univ, one_smul] using hh
  apply h
  intro s hs u hu Y
  obtain ⟨w, R, Δ, A, B, hw, ⟨i, hi⟩, hR, hY, hΔ, htr, hB, hK', hRef, hn⟩ := hRay s hs u hu
  let rows : Fin k ↪ J := ⟨fun l ↦ (l, i, r), fun _ _ h ↦ congrArg Prod.fst h⟩
  refine ⟨fun q ↦ w q.2.2 q.2.1, rows, w r i, w r, fun j ↦ (partialTraceRight B j j).re,
    fun _ ↦ hw _ _, hi, fun _ ↦ le_rfl, hw r,
    fun j ↦ (Complex.nonneg_iff.mp (hB.partialTraceRight.diag_nonneg (i := j))).1, ?_⟩
  intro t ht Z M
  have hM : M = Z t * checkerboardRayWhitenedTrace (w r)
      (fun j ↦ (partialTraceRight B j j).re) t := by
    refine Eq.trans ?_ (cbSigned_spectral_reference w hw (hR.comp hp)
      (Y := Y) (fun q ↦ hY q.2) r (partialTraceRight B) ht.le)
    apply integral_congr_ae
    filter_upwards with q
    exact congrArg (· * Real.exp (-(t * Y q))) (hRef q.2)
  refine ⟨hM, ?_⟩
  rw [hM, ← hK']
  have hI := cbSigned_tilt_integrable hmn (hmz.comp hp.measurable)
    (hmz₀.comp hp.measurable) (hmz'.comp hp.measurable) hPos' hInt hs hu ht
  exact cbSigned_haar_tilt es hW w hw hR hY r Δ hΔ htr A B hB hn ht.le hI

end PEPSProofs.ReadoutBorn
