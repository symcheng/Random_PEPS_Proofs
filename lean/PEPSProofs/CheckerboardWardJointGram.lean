import PEPSProofs.CheckerboardWardBoundary
import PEPSProofs.CheckerboardWardInverse

/-! The Gaussian inequality fd:eq:checker6jointgram in an eigenbasis.
The trace-zero probe may even have complex entries without symmetry. -/

open MeasureTheory Set QICLean.ComplexGaussian
open scoped NNReal ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I]

def cbWardSignal (C : I × I → ℂ) (g : Sample I) := Complex.normSq (deletionRawQuadratic C g)

theorem cbWard_signal_integrable (C : I × I → ℂ) :
    Measurable (cbWardSignal C) ∧ Integrable (cbWardSignal C) (law I) := by
  have hCoord (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    change Measurable (fun g ↦ coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hf : Measurable (cbWardSignal C) := by
    unfold cbWardSignal deletionRawQuadratic
    fun_prop
  have hMem : MemLp (deletionRawQuadratic C) 2 (law I) := by
    unfold deletionRawQuadratic
    exact memLp_finsetSum _ fun a _ ↦ (memLp_coordinate_mul_conj a.1 a.2).const_mul _
  refine ⟨hf, ?_⟩
  unfold cbWardSignal
  simpa only [Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq

/-- Tonelli followed by the prescribed tilt moment, with the same
readout in both integrals. -/
theorem cbWard_transform (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (f : Sample I → ℝ) (hf : Measurable f) (hi : Integrable f (law I)) (hn : ∀ g, 0 ≤ f g)
    (B : ℝ → ℝ) (hb : ∀ t, 0 ≤ t →
      (∫ g, f g * Real.exp (-(t * checkerboardGaussianRayReadout e g)) ∂law I) =
        checkerboardGaussianRayNormalizer e t * B t) :
    (∫⁻ g, ENNReal.ofReal (f g * (checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (cbWardDensity e t * B t) := by
  have hm := checkerboardGaussianRayReadout_measurable e
  have hp := checkerboardGaussianRayReadout_ae_pos he (cbWard_purity_pos e hs rfl).1
  simp_rw [ENNReal.ofReal_mul (hn _)]
  rw [deletion_weighted_inverse_laplace (law I) _ _ hm hf.ennreal_ofReal hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 := (mem_Ioi.mp ht).le
  have hI : Integrable (fun g ↦ f g * Real.exp (-(t * checkerboardGaussianRayReadout e g))) (law I) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [hp] with g hg
    rw [Real.norm_of_nonneg (mul_nonneg (hn g) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (hn g) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht0 hg.le)))
  simp_rw [← ENNReal.ofReal_mul (hn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun g ↦ mul_nonneg (hn g) (Real.exp_nonneg _)),
    hb t ht0, ← ENNReal.ofReal_mul ht0, cbWardDensity, mul_assoc]

theorem cbWard_transform_bare (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1) :
    (∫⁻ g, ENNReal.ofReal ((checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (cbWardDensity e t) := by
  simpa only [one_mul, mul_one] using cbWard_transform e he hs (fun _ ↦ 1) measurable_const
    (integrable_const 1) (fun _ ↦ zero_le_one) (fun _ ↦ 1) (fun t ht ↦ by
      simpa only [checkerboardRayMass, one_mul, mul_one] using checkerboardGaussianRayMass_eq he ht)

theorem cbWard_transform_signal (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (C : I × I → ℂ) :
    (∫⁻ g, ENNReal.ofReal (cbWardSignal C g * (checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (cbWardDensity e t * cbWardGram (cbWardDeficit e t) C) := by
  classical
  obtain ⟨hm, hi⟩ := cbWard_signal_integrable C
  refine cbWard_transform e he hs _ hm hi (fun _ ↦ Complex.normSq_nonneg _) _ fun t ht ↦ ?_
  let u (i : I) : ℝ≥0 := ⟨t * e i, mul_nonneg ht (he i)⟩
  let M := ∏ i, (1 + t * e i)
  have hp : 0 < M := Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  have hu (i) : (u i : ℝ) = t * e i := rfl
  have hz : checkerboardGaussianRayNormalizer e t = M⁻¹ := by
    simp only [M, checkerboardGaussianRayNormalizer, Finset.prod_inv_distrib]
  have hw (g : Sample I) : deletionComplexTiltWeight u g * Complex.normSq (deletionRawQuadratic C g) =
      M * (cbWardSignal C g * Real.exp (-(t * checkerboardGaussianRayReadout e g))) := by
    rw [deletionComplexTiltWeight, Finset.prod_mul_distrib, ← Real.exp_sum]
    simp only [hu, M, checkerboardGaussianRayReadout, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc, cbWardSignal]
    ring
  have h := cbWard_tilt_gram e he C ht
  change (∫ g, deletionComplexTiltWeight u g * Complex.normSq (deletionRawQuadratic C g) ∂law I) =
    cbWardGram (cbWardDeficit e t) C at h
  simp_rw [hw, integral_const_mul] at h
  rw [hz, ← h, inv_mul_cancel_left₀ hp.ne']

theorem cbWard_joint_lintegral (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {m : ℕ} (hm : 0 < m)
    (hr : cbWardMultiplicity e m) (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0) :
    (∫⁻ g, ENNReal.ofReal (cbWardSignal C g * (checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) ≤
      ENNReal.ofReal (cbWardJointCoeff m P * cbWardSize C) *
        ∫⁻ g, ENNReal.ofReal ((checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I := by
  rw [cbWard_transform_signal e he hs, cbWard_transform_bare e he hs]
  exact cbWard_gram_lintegral e he hs hP hm hr C hC

/-- Three nonzero modes suffice to dominate the tail by the gamma
density with shape three, up to a finite constant. -/
theorem cbWard_three_modes (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (J : Finset I) (hj : J.card = 3)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hl : ∀ i ∈ J, δ ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    checkerboardGaussianRayNormalizer e t ≤ (δ⁻¹) ^ 3 * (1 + t / 3) ^ (-(3 : ℝ)) := by
  classical
  have hp (i) : 0 < 1 + t * e i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  have hu (i) (hi : i ∈ J) : (1 + t * e i)⁻¹ ≤ δ⁻¹ * (1 + t / 3)⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    nlinarith only [hd', mul_le_mul_of_nonneg_left (hl i hi) ht, mul_nonneg ht hd.le]
  calc
    _ ≤ ∏ i ∈ J, (1 + t * e i)⁻¹ :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ J)
        (fun i _ ↦ (inv_pos.mpr (hp i)).le) (fun i _ _ ↦
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (he i))))
    _ ≤ ∏ _i ∈ J, δ⁻¹ * (1 + t / 3)⁻¹ :=
      Finset.prod_le_prod₀ (fun i _ ↦ (inv_pos.mpr (hp i)).le) hu
    _ = _ := by
      rw [Finset.prod_const, hj, mul_pow, inv_pow, Real.rpow_neg (by positivity)]
      norm_num

theorem cbWard_inverse_finite (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (hrank : 2 < (Finset.univ.filter (fun i ↦ 0 < e i)).card) :
    (∫⁻ g, ENNReal.ofReal ((checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) < ⊤ := by
  obtain ⟨J, hj, hj'⟩ := Finset.exists_subset_card_eq hrank
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image J e (Finset.card_pos.mp (by omega))
  let δ := min (e i) 1
  have hd : 0 < δ := lt_min (Finset.mem_filter.mp (hj hi)).2 zero_lt_one
  have hl (j) (hh : j ∈ J) : δ ≤ e j := (min_le_left _ _).trans (hm j hh)
  rw [cbWard_transform_bare e he hs]
  calc
    _ ≤ ENNReal.ofReal (δ⁻¹ ^ 3) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal ((1 + t / 3) ^ (-(3 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := (mem_Ioi.mp ht).le
      rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ⁻¹ ^ 3),
        mul_left_comm (δ⁻¹ ^ 3)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (cbWard_three_modes e he J hj' hd (min_le_right _ _) hl ht0) ht0)
    _ < ⊤ := by
      rw [deletion_scaled_reference_lintegral (show (2 : ℝ) < 3 by norm_num)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Equation fd:eq:checker6jointgram in an eigenbasis. Its rank assumption
counts the positive eigenvalues with multiplicity. No bound P < 1/2
is needed for this comparison. -/
theorem cbWard_joint_gram (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (hrank : 2 < (Finset.univ.filter (fun i ↦ 0 < e i)).card)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {m : ℕ} (hm : 0 < m)
    (hr : cbWardMultiplicity e m) (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0) :
    let Y := checkerboardGaussianRayReadout e
    let w := fun g ↦ (Y g ^ 2)⁻¹
    (∀ᵐ g ∂law I, 0 < Y g) ∧ Integrable w (law I) ∧
    Integrable (fun g ↦ cbWardSignal C g * w g) (law I) ∧
    (∫ g, cbWardSignal C g * w g ∂law I) ≤
      cbWardJointCoeff m P * cbWardSize C * ∫ g, w g ∂law I := by
  intro Y w
  have hb := cbWard_joint_lintegral e he hs hP hm hr C hC
  have ht := cbWard_inverse_finite e he hs hrank
  obtain ⟨hpos, hp⟩ := cbWard_purity_pos e hs hP
  have hw : Measurable w := ((checkerboardGaussianRayReadout_measurable e).pow_const 2).inv
  have hn : 0 ≤ᵐ[law I] w := ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hn' : 0 ≤ᵐ[law I] (fun g ↦ cbWardSignal C g * w g) :=
    hn.mono fun _ h ↦ mul_nonneg (Complex.normSq_nonneg _) h
  have hi : Integrable w (law I) :=
    ⟨hw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ht⟩
  have hi' : Integrable (fun g ↦ cbWardSignal C g * w g) (law I) :=
    ⟨((cbWard_signal_integrable C).1.mul hw).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn').mpr (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht))⟩
  refine ⟨checkerboardGaussianRayReadout_ae_pos he hpos, hi, hi', ?_⟩
  have hN : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hk : 0 ≤ cbWardJointCoeff m P * cbWardSize C := by unfold cbWardJointCoeff; positivity
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk (integral_nonneg_of_ae hn))).mp
  rw [ENNReal.ofReal_mul hk, ofReal_integral_eq_lintegral_ofReal hi hn,
    ofReal_integral_eq_lintegral_ofReal hi' hn']
  exact hb

/-- Six identical rows supply the rank and multiplicity hypotheses
and give the scalar coefficient 7/3. -/
theorem cbWard_joint_six (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ q : Fin 6 × I, u q.2 = 1)
    {P : ℝ} (hP : ∑ q : Fin 6 × I, u q.2 ^ 2 = P)
    (C : (Fin 6 × I) × (Fin 6 × I) → ℂ) (hC : (∑ i, C (i, i)) = 0) :
    let Y := checkerboardGaussianRayReadout (fun q : Fin 6 × I ↦ u q.2)
    let w := fun g ↦ (Y g ^ 2)⁻¹
    Integrable (fun g ↦ cbWardSignal C g * w g) (law (Fin 6 × I)) ∧
    (∫ g, cbWardSignal C g * w g ∂law (Fin 6 × I)) ≤
      (1 + 7 / 3 * P / (1 + P)) * cbWardSize C * ∫ g, w g ∂law (Fin 6 × I) := by
  classical
  let e := fun q : Fin 6 × I ↦ u q.2
  obtain ⟨i, hi⟩ := (cbWard_purity_pos e hs hP).1
  obtain ⟨r, hr⟩ := cbWard_repeated u 6 i hi.ne'
  have hsub : Finset.univ.image r ⊆ Finset.univ.filter (fun j ↦ 0 < e j) := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_eq hi (hr k).symm⟩
  have hrank : 2 < (Finset.univ.filter (fun j ↦ 0 < e j)).card := by
    apply lt_of_lt_of_le _ (Finset.card_le_card hsub)
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
    decide
  have h := (cbWard_joint_gram e (fun q ↦ hu q.2) hs hrank hP (by decide : 0 < 6)
    (cbWard_repeated u 6) C hC).2.2
  have hc : cbWardJointCoeff 6 P = 1 + 7 / 3 * P / (1 + P) := by
    norm_num [cbWardJointCoeff]
  rw [hc] at h
  exact h

end PEPSProofs.ReadoutBorn
