import PEPSProofs.ReadoutDeletionEightDimerPure
import PEPSProofs.ReadoutSeedBareMoment

/-! The initial adjacent pair has no closed legs. Its two-row Wishart
floor reduces the conditional energy to a Gaussian on four coordinates. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem inverseEnergy_mul {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 ≤ y) :
    readoutInverseEnergy r (x * y) = (ENNReal.ofReal x)⁻¹ ^ r * readoutInverseEnergy r y := by
  rcases eq_or_lt_of_le hy with h | h
  · subst y
    rcases eq_or_lt_of_le hr with h | h
    · simp [← h, readoutInverseEnergy]
    · have hx₀ : (ENNReal.ofReal x)⁻¹ ^ r ≠ 0 :=
        (ENNReal.rpow_pos_of_nonneg (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) hr).ne'
      simp [readoutInverseEnergy, ENNReal.top_rpow_of_pos h, hx₀]
  · change readoutInverseEnergy r (x * y) =
      readoutInverseEnergy r x * readoutInverseEnergy r y
    rw [readoutInverseEnergy_of_pos hr (mul_pos hx h), readoutInverseEnergy_of_pos hr hx,
      readoutInverseEnergy_of_pos hr h, Real.mul_rpow hx.le h.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]

private theorem inverseEnergy_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (readoutInverseEnergy r) :=
  fun _ _ h ↦ ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h)) hr

private theorem nonneg_rpow_le_one_add {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (x : ℝ≥0∞) :
    x ^ r ≤ 1 + x ^ s := by
  rcases le_total x 1 with hx | hx
  · exact (by simpa using ENNReal.rpow_le_rpow hx hr : x ^ r ≤ 1).trans (le_self_add)
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hrs).trans le_add_self

private theorem dimer_stdGaussian_inverse_norm_finite {I : Type*} [Fintype I]
    (hI : 3 < Fintype.card I) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 3) :
    (∫⁻ x : EuclideanSpace ℂ I, readoutInverseEnergy r (‖x‖ ^ 2) ∂stdGaussian _) < ∞ := by
  let p := Fintype.card I
  let e := (reindexSample (Fintype.equivFin I).symm).trans sampleEquiv
  have hIso : MeasurePreserving e (law (Fin p)) (stdGaussian _) := by
    exact (show MeasurePreserving (sampleEquiv (ι := I)) (law I) (stdGaussian _) from
      ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩).comp (reindexSample_measurePreserving _)
  let f (x : EuclideanSpace ℂ I) := readoutInverseEnergy r (‖x‖ ^ 2)
  have hf : Measurable f := (measurable_readoutInverseEnergy _).comp (continuous_norm.pow 2).measurable
  let b (x : Sample (Fin p)) := ENNReal.ofReal (gaussianColumnMean x ^ (-3 : ℝ))
  have hb : Measurable b := by unfold b; fun_prop
  rw [← hIso.lintegral_comp hf]
  refine lt_of_le_of_lt (b := ∫⁻ x, 1 + b x ∂law (Fin p)) (lintegral_mono_ae ?_) ?_
  · filter_upwards [gaussianColumnEnergy_ae_pos (by omega : 0 < p)] with x hx
    have hNorm : ‖e x‖ ^ 2 = 2 * gaussianColumnEnergy x := by
      rw [LinearIsometryEquiv.norm_map]
      exact seedRow_norm_sq x
    have hMean : gaussianColumnMean x = gaussianColumnEnergy x / p := rfl
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hLe : gaussianColumnMean x ≤ ‖e x‖ ^ 2 := by
      rw [hNorm, hMean]
      exact (div_le_self hx.le hp).trans (by rw [two_mul]; exact le_add_of_nonneg_right hx.le)
    have hpos : 0 < gaussianColumnMean x := by rw [hMean]; exact div_pos hx (by linarith)
    change readoutInverseEnergy r (‖e x‖ ^ 2) ≤ _
    refine (inverseEnergy_antitone hr hLe).trans ?_
    unfold b
    rw [← readoutInverseEnergy_of_pos (by norm_num : (0 : ℝ) ≤ 3) hpos]
    exact nonneg_rpow_le_one_add hr hr₁ _
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    change 1 + (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-3 : ℝ)) ∂law (Fin p)) < ∞
    rw [gaussianColumn_inverse_third_lintegral (show 3 < p from hI)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

private def dimerInitialMatrix {D : ℕ} (x : SeedEndpoint D) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin D) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ seedWishartRows x.1 x.2

private theorem dimerInitialMatrix_floor {D : ℕ} (x : SeedEndpoint D)
    (hx : 0 < seedWishartDet x.1 x.2) :
    let M := dimerInitialMatrix x
    (M * Mᴴ - (((seedWishartInvTrace x.1 x.2)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
  intro M
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B := seedWishartGram x.1 x.2
  let d : ℂ := ((seedWishartInvTrace x.1 x.2)⁻¹ : ℝ)
  have hA : A.PosSemidef := Matrix.PosSemidef.one
  have h := hA.kronecker (seedWishartGram_spectral_floor x.1 x.2 hx)
  have hK : A ⊗ₖ (B - d • 1) = A ⊗ₖ B - d • 1 := by
    have hSub : A ⊗ₖ (B - d • 1) = A ⊗ₖ B - A ⊗ₖ (d • 1) := by
      ext1 i j
      exact mul_sub _ _ _
    rw [hSub, Matrix.kronecker_smul, show A = 1 from rfl, Matrix.one_kronecker_one]
  change (A ⊗ₖ (B - d • 1)).PosSemidef at h
  rw [hK] at h
  simpa only [M, dimerInitialMatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, seedWishartGram, A, B, d] using h

private theorem seedRowGram_energy_floor {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I J ℂ) {m : ℝ}
    (hM : (M * Mᴴ - (m : ℂ) • 1).PosSemidef) (x : EuclideanSpace ℂ I) :
    m * ‖x‖ ^ 2 ≤ ⟪(M * Mᴴ).toEuclideanLin x, x⟫_ℝ := by
  have h : 0 ≤ (star x.ofLp ⬝ᵥ ((M * Mᴴ - (m : ℂ) • 1) *ᵥ x.ofLp)).re :=
    hM.re_dotProduct_nonneg x.ofLp
  have hExpr : ⟪(M * Mᴴ - (m : ℂ) • 1).toEuclideanLin x, x⟫_ℝ =
      (star x.ofLp ⬝ᵥ ((M * Mᴴ - (m : ℂ) • 1) *ᵥ x.ofLp)).re := by
    rw [real_inner_comm, seedEuclidean_real_inner_eq]
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hExpr] at h
  simp only [Matrix.toEuclideanLin, map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left, seedEuclidean_real_inner_eq,
    inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] at h
  have hnorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hnorm] at h
  rw [seedEuclidean_real_inner_eq]
  exact sub_nonneg.mp h

private theorem dimerInitialMatrix_slice {D : ℕ} (x : SeedEndpoint D) (hx : 0 < seedWishartDet x.1 x.2)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) (hc : 0 < c) :
    (∫⁻ y, readoutInverseEnergy r (c * ‖(dimerInitialMatrix x).toEuclideanLin y‖ ^ 2) ∂stdGaussian _) ≤
      (ENNReal.ofReal (c * (seedWishartInvTrace x.1 x.2)⁻¹))⁻¹ ^ r *
        ∫⁻ z : EuclideanSpace ℂ (Fin 2 × Fin 2), readoutInverseEnergy r (‖z‖ ^ 2) ∂stdGaussian _ := by
  have hF : Measurable (fun t : ℝ ↦ readoutInverseEnergy r (c * t)) :=
    (measurable_readoutInverseEnergy r).comp (measurable_const.mul measurable_id)
  rw [readoutGaussian_energy_eq_covariance (dimerInitialMatrix x) hF]
  have hM : Measurable (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ readoutInverseEnergy r (‖z‖ ^ 2)) :=
    (measurable_readoutInverseEnergy r).comp (continuous_norm.pow 2).measurable
  rw [← lintegral_const_mul _ hM]
  refine lintegral_mono fun z ↦ ?_
  rw [← inverseEnergy_mul hr (mul_pos hc (inv_pos.mpr (seedWishartInvTrace_pos _ _ hx))) (sq_nonneg _), mul_assoc]
  exact inverseEnergy_antitone hr (mul_le_mul_of_nonneg_left
    (seedRowGram_energy_floor _ (dimerInitialMatrix_floor x hx) z) hc.le)

private theorem dimerInitialMatrix_apply {D : ℕ} (x : SeedEndpoint D)
    (y : EuclideanSpace ℂ (Fin 2 × Fin D)) (i j : Fin 2) :
    (dimerInitialMatrix x).toEuclideanLin y (j, i) =
      ∑ k : Fin D, seedRawLeaf x (i, k) * y (j, k) := by
  simp only [dimerInitialMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, seedRawLeaf_entry]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.one_apply_eq, one_mul]
  · intro t _ ht
    simp [Matrix.one_apply_ne (Ne.symm ht)]
  · simp

private theorem readoutPure_initialMatrix_norm_sq {D : ℕ} {R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1) (c : ℂ)
    (x : SeedEndpoint D) (y : EuclideanSpace ℂ (Fin 2 × Fin D)) :
    ‖readoutDimerPureVector ψ.ofLp c (seedRawLeaf x) y‖ ^ 2 =
      ‖c‖ ^ 2 * ‖(dimerInitialMatrix x).toEuclideanLin y‖ ^ 2 := by
  let u := (dimerInitialMatrix x).toEuclideanLin y
  have hEntry (i j : Fin 2) (r : R) :
      readoutDimerPureVector ψ.ofLp c (seedRawLeaf x) y (i, j, r) = ψ r * c * u (j, i) := by
    rw [show u (j, i) = _ from dimerInitialMatrix_apply x y i j]
    simp only [readoutDimerPureVector, PiLp.toLp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hN : ∑ r, ‖ψ r‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hEntry, norm_mul, mul_pow, ← Finset.sum_mul, hN, one_mul]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, mul_comm (‖c‖ ^ 2)]
  rfl

set_option maxHeartbeats 1000000 in
/-- At zero closed legs, the pure-exterior dimer has a finite inverse
moment at every order in [0,3] when D≥6. -/
theorem readoutDimerPure_initial_inverse_finite {n : ℕ} (hn : 4 < n) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 3) {R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1) {c : ℂ} (hc : c ≠ 0) :
    let K := Fin 2 × Fin (n + 1)
    (∫⁻ z : EuclideanSpace ℂ K × EuclideanSpace ℂ K,
      readoutInverseEnergy r (‖readoutDimerPureVector ψ.ofLp c z.1 z.2‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) < ∞ := by
  intro K
  let μ := seedEndpointLaw (n + 1)
  let ν := stdGaussian (EuclideanSpace ℂ K)
  let f (z : EuclideanSpace ℂ K × EuclideanSpace ℂ K) :=
    readoutInverseEnergy r (‖readoutDimerPureVector ψ.ofLp c z.1 z.2‖ ^ 2)
  have hf : Measurable f := by
    apply (measurable_readoutInverseEnergy r).comp
    simp only [EuclideanSpace.norm_sq_eq, readoutDimerPureVector]
    refine Finset.measurable_fun_sum _ fun o _ ↦ (Measurable.norm ?_).pow_const _
    exact Finset.measurable_fun_sum _ fun k _ ↦ by fun_prop
  let _ : SFinite μ := inferInstanceAs (SFinite ((law (Fin (n + 1))).prod (law (Fin (n + 1)))))
  let _ : SFinite ν := inferInstanceAs (SFinite (stdGaussian (EuclideanSpace ℂ (Fin 2 × Fin (n + 1)))))
  let e := (seedRawLeaf_measurePreserving (n + 1)).prod (MeasurePreserving.id ν)
  change (∫⁻ z, f z ∂ν.prod ν) < ∞
  rw [← e.lintegral_comp hf]
  have hf' : Measurable (fun z : SeedEndpoint (n + 1) × EuclideanSpace ℂ K ↦ f (seedRawLeaf z.1, z.2)) :=
    hf.comp e.measurable
  change (∫⁻ z : SeedEndpoint (n + 1) × EuclideanSpace ℂ K, f (seedRawLeaf z.1, z.2) ∂μ.prod ν) < ∞
  rw [lintegral_prod _ hf'.aemeasurable]
  let g (x : SeedEndpoint (n + 1)) := ENNReal.ofReal (seedWishartInvTrace x.1 x.2 ^ 4)
  let C := ∫⁻ z : EuclideanSpace ℂ (Fin 2 × Fin 2), readoutInverseEnergy r (‖z‖ ^ 2) ∂stdGaussian _
  let a := (ENNReal.ofReal (‖c‖ ^ 2))⁻¹ ^ r
  have hC : C < ∞ := dimer_stdGaussian_inverse_norm_finite
    (by norm_num : 3 < Fintype.card (Fin 2 × Fin 2)) hr hr₁
  have hG : (∫⁻ x, g x ∂μ) < ∞ := by
    unfold g μ seedEndpointLaw
    rw [← ofReal_integral_eq_lintegral_ofReal (seedWishart_inverse_trace_fourth hn).2
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hA : a < ∞ := by
    unfold a
    exact ENNReal.rpow_lt_top_of_nonneg hr
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))).ne
  have hm : Measurable g := ((seedWishartInvTrace_measurable (n + 1)).pow_const 4).ennreal_ofReal
  refine lt_of_le_of_lt (b := ∫⁻ x, (a * C) * (1 + g x) ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [(seedWishart_inverse_trace_fourth hn).1] with x hx
    have hpos : 0 < seedWishartInvTrace x.1 x.2 := seedWishartInvTrace_pos _ _ hx
    have hc' : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    change (∫⁻ y, readoutInverseEnergy r (‖readoutDimerPureVector ψ.ofLp c (seedRawLeaf x) y‖ ^ 2) ∂ν) ≤ _
    simp_rw [readoutPure_initialMatrix_norm_sq ψ hψ c x]
    refine (dimerInitialMatrix_slice x hx hr _ hc').trans ?_
    change readoutInverseEnergy r (‖c‖ ^ 2 * (seedWishartInvTrace x.1 x.2)⁻¹) * C ≤ _
    rw [inverseEnergy_mul hr hc' (inv_nonneg.mpr hpos.le),
      show readoutInverseEnergy r (seedWishartInvTrace x.1 x.2)⁻¹ =
        (ENNReal.ofReal (seedWishartInvTrace x.1 x.2)) ^ r by
        rw [readoutInverseEnergy, ENNReal.ofReal_inv_of_pos hpos, inv_inv]]
    change a * (ENNReal.ofReal (seedWishartInvTrace x.1 x.2)) ^ r * C ≤ _
    rw [mul_right_comm a]
    gcongr
    unfold g
    rw [ENNReal.ofReal_pow hpos.le, ← ENNReal.rpow_natCast]
    exact nonneg_rpow_le_one_add hr (hr₁.trans (by norm_num)) _
  · have hm' : Measurable (fun x : SeedEndpoint (n + 1) ↦ 1 + g x) := measurable_const.add hm
    rw [lintegral_const_mul _ hm', lintegral_add_left measurable_const]
    let _ : IsProbabilityMeasure μ :=
      inferInstanceAs (IsProbabilityMeasure ((law (Fin (n + 1))).prod (law (Fin (n + 1)))))
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hC) (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hG⟩)

/-- The fixed seed constant after the two exterior Schmidt reductions. -/
def readoutDimerSeedBound (D : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Sample (Fin 2 × Fin D) × Sample (Fin 2 × Fin D),
    ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-r)) ∂(law _).prod (law _)

theorem readoutDimerSeedBound_finite {D : ℕ} (hD : 6 ≤ D) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 3) :
    readoutDimerSeedBound D r < ∞ := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  let ψ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have hc : readoutDimerScale 2 2 (n + 1) ≠ 0 := by
    unfold readoutDimerScale
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity : 0 < (4 : ℝ) * 2 * 2 * (n + 1))))
  have h := readoutDimerPure_initial_inverse_finite (by omega : 4 < n) hr hr₁ ψ hψ hc
  dsimp only at h
  rwa [readoutDimerPureMoment_eq_Frobenius (by decide : 0 < (2 : ℕ))
    (by decide : 0 < (2 : ℕ)) (by omega : 0 < n + 1) hr ψ hψ] at h

/-- The fully traced initial adjacent-pair charge with an arbitrary
fixed unit exterior purification. -/
theorem readoutDimerMoment_initial_le {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : 1 ≤ r)
    {E F R : Type*} [Fintype E] [Fintype F] [Fintype R]
    [DecidableEq E] [DecidableEq F] [DecidableEq R]
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (F × (Fin 2 × Fin D)) × EuclideanSpace ℂ (E × (Fin 2 × Fin D)),
      readoutInverseEnergy r (‖readoutDimerVector ψ.ofLp (readoutDimerScale 2 2 D) z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ≤ readoutDimerSeedBound D r := by
  apply readoutDimerMoment_le_pure hr ψ hψ
  intro φ hφ
  exact (readoutDimerPureMoment_eq_Frobenius (by decide) (by decide) hD (by linarith) φ hφ).le

end PEPSProofs.ReadoutBorn
