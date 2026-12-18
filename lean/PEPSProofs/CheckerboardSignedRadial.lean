import PEPSProofs.CheckerboardMixedSpectatorActualWickBound

/-! Recover the radial integral of the averaged signed term in fd:eq:checker6signed. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cbSigned_radial_marginal {Y : Ω → ℝ} {b R : ℝ → ℝ}
    (hY : Measurable Y) (hb : Measurable b) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t)
    (hR : ∀ t ∈ Ioi 0, 0 ≤ R t)
    (hi : Integrable (fun z ↦ R z.1) (checkerboardRayJoint μ b Y)) :
    ENNReal.ofReal (∫ z, R z.1 ∂checkerboardRayJoint μ b Y) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ 2 * (checkerboardRayMass μ Y t * b t) * R t) := by
  let w := checkerboardRayWeight b Y
  have hm : Measurable w := by unfold w checkerboardRayWeight; fun_prop
  have hn : ∀ᵐ z ∂checkerboardRayBase μ, 0 ≤ w z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)] with z hz
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hb₀ _ hz)) (Real.exp_nonneg _)
  have ht : ∀ᵐ z ∂checkerboardRayBase μ, ENNReal.ofReal (w z) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [checkerboardRayJoint, integrable_withDensity_iff hm.ennreal_ofReal ht] at hi
  let f := fun z : ℝ × Ω ↦ R z.1 * w z
  have hf : Integrable f (checkerboardRayBase μ) :=
    hi.congr (hn.mono fun z hz ↦ by simp only [f, ENNReal.toReal_ofReal hz])
  have he : (∫ z, R z.1 ∂checkerboardRayJoint μ b Y) = ∫ z, f z ∂checkerboardRayBase μ := by
    rw [checkerboardRayJoint, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal ht]
    exact integral_congr_ae (hn.mono fun z hz ↦ by simp [f, ENNReal.toReal_ofReal hz, mul_comm])
  have hx (t : ℝ) : (∫ ω, f (t, ω) ∂μ) = t ^ 2 * (checkerboardRayMass μ Y t * b t) * R t := by
    simp only [f, w, checkerboardRayWeight, integral_const_mul, checkerboardRayMass]
    ring
  rw [he, checkerboardRayBase, integral_prod _ hf, ofReal_integral_eq_lintegral_ofReal hf.integral_prod_left]
  · simp_rw [hx]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact integral_nonneg fun _ ↦ mul_nonneg (hR _ ht')
    (mul_nonneg (mul_nonneg (sq_nonneg _) (hb₀ _ ht')) (Real.exp_nonneg _))

theorem cbSigned_radial_weighted {Y : Ω → ℝ} {b R : ℝ → ℝ}
    (hY : Measurable Y) (hb : Measurable b) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t)
    (hR : ∀ t ∈ Ioi 0, 0 ≤ R t)
    (hw : Integrable (checkerboardRayWeight b Y) (checkerboardRayBase μ))
    (hi : Integrable (fun z ↦ R z.1) (checkerboardRayJoint μ b Y))
    (hu : (∫ z, R z.1 ∂checkerboardRayJoint μ b Y) ≤
      (373 / 100 : ℝ) * ∫ _ : ℝ × Ω, (1 : ℝ) ∂checkerboardRayJoint μ b Y) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (checkerboardRayMass μ Y t * b t) * R t)) ≤
      ENNReal.ofReal (373 / 100) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (checkerboardRayMass μ Y t * b t)) := by
  have hm : Measurable (checkerboardRayWeight b Y) := by unfold checkerboardRayWeight; fun_prop
  have h1 : Integrable (fun _ ↦ (1 : ℝ)) (checkerboardRayJoint μ b Y) := by
    rw [checkerboardRayJoint, integrable_withDensity_iff hm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply hw.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)] with z hz
    have hn : 0 ≤ checkerboardRayWeight b Y z :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hb₀ _ hz)) (Real.exp_nonneg _)
    simp only [one_mul, ENNReal.toReal_ofReal hn]
  have he := cbSigned_radial_marginal hY hb hb₀ (R := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) h1
  simp only [mul_one] at he
  rw [← cbSigned_radial_marginal hY hb hb₀ hR hi, ← he, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hu

theorem cbSigned_radial_scale {R M F : ℝ → ℝ} {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hp : ∀ t ∈ Ioi 0, |F t| ≤ K * R t * M t)
    (h : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * M t * R t)) ≤
      ENNReal.ofReal (373 / 100) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * M t)) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * a * |F t|)) ≤
      ENNReal.ofReal (K * (373 / 100)) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * a * M t) := by
  have he (t : ℝ) : ENNReal.ofReal (t ^ 2 * a * M t) =
      ENNReal.ofReal a * ENNReal.ofReal (t ^ 2 * M t) := by
    rw [← ENNReal.ofReal_mul ha]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK]
  refine le_trans ?_ ((mul_le_mul_right h (ENNReal.ofReal (K * a))).trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← ENNReal.ofReal_mul (mul_nonneg hK ha)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hp t ht)
      (mul_nonneg (sq_nonneg t) ha)).trans_eq (by ring))
  rw [ENNReal.ofReal_mul hK]
  ac_rfl

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Cost of the signed term on a single ray. The normalizer sees every
coordinate of the joint denominator, the reference only the retained block. -/
theorem cbSigned_radial_spectrum {k : ℕ} (hk : 4 ≤ k)
    (e : J → ℝ) (he : ∀ j, 0 ≤ e j) (rows : Fin k ↪ J)
    {δ : ℝ} (hδ : 0 < δ) (hre : ∀ r, δ ≤ e (rows r))
    (d a : I → ℝ) (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 ≤ a i)
    {K w : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) {F M : ℝ → ℝ}
    (hM : ∀ t > 0, M t = checkerboardGaussianRayNormalizer e t * checkerboardRayWhitenedTrace d a t)
    (hp : ∀ t > 0, |F t| ≤ K * Real.sqrt
      ((-t * deriv (checkerboardGaussianRayNormalizer e) t /
        checkerboardGaussianRayNormalizer e t) ^ 2 + 4) * M t) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * w * |F t|)) ≤
      ENNReal.ofReal (K * (373 / 100)) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * w * M t) := by
  let b := checkerboardRayWhitenedTrace d a
  let Y := checkerboardGaussianRayReadout e
  let Z := checkerboardGaussianRayNormalizer e
  let R (t : ℝ) := Real.sqrt ((-t * deriv Z t / Z t) ^ 2 + 4)
  have hb := measurable_checkerboardRayWhitenedTrace d a
  have h₀ (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ b t :=
    (checkerboardRayWhitenedTrace_bounds d a hd ha ht).1
  have hB (t : ℝ) (ht : t ∈ Ici 0) : b t ≤ ∑ i, a i :=
    (checkerboardRayWhitenedTrace_bounds d a hd ha ht).2
  have hpositive : ∃ j, 0 < e j := ⟨rows ⟨0, by omega⟩, hδ.trans_le (hre _)⟩
  have hMass := checkerboardGaussianRayWeight_integrable_of_repeated_eigenvalue e he
    rows (by simpa using hk) hδ hre hb (fun t ht ↦ h₀ t (mem_Ioi.mp ht).le) (fun t ht ↦ hB t (mem_Ioi.mp ht).le)
  obtain ⟨hi, hu⟩ := checkerboardGaussianRay_sqrt_normalizerLogDeriv_integral_le he hpositive
    hb (checkerboardRayWhitenedTrace_antitone d a hd ha) h₀ hB hMass
  have h := cbSigned_radial_weighted (R := R) (checkerboardGaussianRayReadout_measurable e)
    hb (fun t ht ↦ h₀ t (mem_Ioi.mp ht).le) (fun _ _ ↦ Real.sqrt_nonneg _) hMass hi hu
  have heq : M =ᵐ[volume.restrict (Ioi 0)] fun t ↦ checkerboardRayMass (law J) Y t * b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hM t ht, show checkerboardRayMass (law J) Y t = Z t from checkerboardGaussianRayMass_eq he (mem_Ioi.mp ht).le]
  apply cbSigned_radial_scale (R := R) hK hw hp
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans_eq ?_)
  · filter_upwards [heq] with t ht
    rw [ht]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [heq] with t ht
  rw [ht]

/-- It suffices to bound the signed *average* on each ray. No choice of
a measurable family of diagonalizing bases in the two angles is needed. -/
theorem cbSigned_radial_inverse (I J : Type*) [Fintype I] [Fintype J]
    {k : ℕ} (hk : 4 ≤ k) {K : ℝ} (hK : 0 ≤ K)
    {n z z₀ z' : Ω → ℝ} (hmn : Measurable n)
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z') (hz' : Integrable z' μ)
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hInt : Integrable (fun ω ↦ n ω / (z ω * z₀ ω * z' ω)) μ)
    (hMass : (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ) ≠ ∞)
    (hRay : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      let Y := checkerboardLaplaceRayReadout z z₀ z' s u
      ∃ (e : J → ℝ) (rows : Fin k ↪ J) (δ : ℝ) (d a : I → ℝ),
        (∀ j, 0 ≤ e j) ∧ 0 < δ ∧ (∀ r, δ ≤ e (rows r)) ∧ (∀ i, 0 ≤ d i) ∧ (∀ i, 0 ≤ a i) ∧
        ∀ t > 0, let Z := checkerboardGaussianRayNormalizer e
          let M := ∫ ω, z' ω * Real.exp (-(t * Y ω)) ∂μ
          M = Z t * checkerboardRayWhitenedTrace d a t ∧
            |∫ ω, n ω * Real.exp (-(t * Y ω)) ∂μ| ≤ K * Real.sqrt ((-t * deriv Z t / Z t) ^ 2 + 4) * M) :
    |∫ ω, n ω / (z ω * z₀ ω * z' ω) ∂μ| ≤
      K * (373 / 100) * ∫ ω, (z ω * z₀ ω)⁻¹ ∂μ := by
  obtain ⟨hi, he⟩ := checkerboard_signed_laplace_kernel_eq_inverse μ hmn hmz hmz₀ hmz' hPos hInt
  have hF : Measurable (checkerboardSignedLaplaceKernel n z z₀ z') := by
    unfold checkerboardSignedLaplaceKernel
    fun_prop
  rw [← he]
  refine checkerboard_signed_averaged_laplace_le_mixed_inverse μ hF hi hmz hmz₀ hmz'
    hPos hMass (by positivity) ?_
  intro s hs u hu
  let Y := checkerboardLaplaceRayReadout z z₀ z' s u
  let M (t : ℝ) := ∫ ω, z' ω * Real.exp (-(t * Y ω)) ∂μ
  obtain ⟨e, rows, δ, d, a, he, hδ, hre, hd, ha, hp⟩ := hRay s hs u hu
  rw [checkerboard_ray_reference_lintegral_eq_tilted_mean μ hmz hmz₀ hmz' hz'
    (hPos.mono fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩) hs hu (b := M) (fun _ _ ↦ rfl)]
  refine cbSigned_radial_spectrum hk e he rows hδ hre d a hd ha hK (sub_nonneg.mpr hs.2.le)
    (fun t ht ↦ (hp t ht).1) ?_
  intro t ht
  refine le_trans (le_of_eq (congrArg abs (integral_congr_ae ?_))) (hp t ht).2
  filter_upwards with ω
  simp only [checkerboardSignedLaplaceKernel, checkerboardLaplaceRayReadout]
  ring_nf

end PEPSProofs.ReadoutBorn
