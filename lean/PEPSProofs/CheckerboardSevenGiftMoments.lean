import PEPSProofs.CheckerboardSevenDimerSmallEndpoints
import PEPSProofs.ReadoutSeedCoisometry

/-! Exact Gaussian dimension reduction for the density matrices donated
to a checkerboard recipient. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def coordinateInclusion (e : J ↪ I) : Matrix I J ℂ :=
  (1 : Matrix I I ℂ).submatrix id e

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem coordinateInclusion_adjoint (e : J ↪ I) :
    (coordinateInclusion e)ᴴ = (1 : Matrix I I ℂ).submatrix e id := by
  simp [coordinateInclusion]

omit [Fintype J] in
private theorem coordinateInclusion_gram (e : J ↪ I) :
    (coordinateInclusion e)ᴴ * coordinateInclusion e = 1 := by
  rw [coordinateInclusion_adjoint]
  change (1 : Matrix I I ℂ).submatrix e (Equiv.refl I) *
      (1 : Matrix I I ℂ).submatrix (Equiv.refl I) e = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one _ e.injective]

private def restrictGaussian {a : ℕ} (e : J ↪ I) (x : Sample (Fin a × I)) :
    Sample (Fin a × J) :=
  WithLp.toLp 2 fun k ↦ x ((k.1.1, e k.1.2), k.2)

omit [DecidableEq I] [DecidableEq J] in
private theorem coordinate_restrictGaussian {a : ℕ} (e : J ↪ I) (x : Sample (Fin a × I))
    (r : Fin a) (j : J) : coordinate (r, j) (restrictGaussian e x) = coordinate (r, e j) x := by
  simp only [coordinate_apply, restrictGaussian]

/-- Taking a prescribed set of columns of the actual Gaussian array
retains an independent standard Gaussian array. -/
theorem restrictGaussian_measurePreserving (a : ℕ) (e : J ↪ I) :
    MeasurePreserving (restrictGaussian (a := a) e) (law (Fin a × I)) (law (Fin a × J)) := by
  open QICLean.HaarProjection in
  let E : Fin a × J ↪ Fin a × I := (Function.Embedding.refl (Fin a)).prodMap e
  let P := (coordinateInclusion E)ᴴ
  have hP : P * Pᴴ = 1 := by
    dsimp [P]
    rw [Matrix.conjTranspose_conjTranspose, coordinateInclusion_gram]
  open QICLean.HaarProjection in
  have hPr : MeasurePreserving
      ((sampleEquiv (ι := Fin a × J)).symm ∘ P.toEuclideanLin ∘ sampleEquiv (ι := Fin a × I))
      (law (Fin a × I)) (law (Fin a × J)) := by
    have hI : MeasurePreserving (sampleEquiv (ι := Fin a × I))
        (law (Fin a × I)) (stdGaussian (EuclideanSpace ℂ (Fin a × I))) :=
      ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩
    have hJ : MeasurePreserving (sampleEquiv (ι := Fin a × J)).symm
        (stdGaussian (EuclideanSpace ℂ (Fin a × J))) (law (Fin a × J)) :=
      ⟨sampleEquiv.symm.continuous.measurable, stdGaussian_map _⟩
    exact hJ.comp ((seedCoisometry_measurePreserving P hP).comp hI)
  open QICLean.HaarProjection in
  have hEq : restrictGaussian (a := a) e =
      (sampleEquiv (ι := Fin a × J)).symm ∘ P.toEuclideanLin ∘ sampleEquiv (ι := Fin a × I) := by
    funext x
    apply (sampleEquiv (ι := Fin a × J)).injective
    rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    ext ⟨r, j⟩
    change (sampleEquiv (restrictGaussian e x)) (r, j) =
      (P.toEuclideanLin (sampleEquiv x)) (r, j)
    rw [show P = (1 : Matrix (Fin a × I) (Fin a × I) ℂ).submatrix E id from coordinateInclusion_adjoint E]
    simp [sampleEquiv, E, restrictGaussian, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hEq]
  exact hPr

omit [DecidableEq I] [DecidableEq J] in
private theorem probeMatrix_restrictGaussian {a : ℕ} (e : J ↪ I) (x : Sample (Fin a × I)) :
    gaussianProbeMatrix (restrictGaussian e x) = (gaussianProbeMatrix x).submatrix e e := by
  ext i j
  simp only [gaussianProbeMatrix_apply, Matrix.submatrix_apply, gaussianSiteEntry,
    coordinate_restrictGaussian]

omit [Fintype J] [DecidableEq J] in
private theorem coordinateInclusion_sandwich (e : J ↪ I) (M : Matrix I I ℂ) :
    (coordinateInclusion e)ᴴ * M * coordinateInclusion e = M.submatrix e e := by
  rw [coordinateInclusion_adjoint]
  have hLeft : (1 : Matrix I I ℂ).submatrix e id * M = M.submatrix e id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hLeft]
  ext i j
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.one_apply]

omit [DecidableEq J] in
private theorem probeTrace_restrictGaussian {a : ℕ} (e : J ↪ I) (τ : Matrix J J ℂ)
    (x : Sample (Fin a × I)) :
    gaussianProbeTrace (coordinateInclusion e * τ * (coordinateInclusion e)ᴴ) x =
      gaussianProbeTrace τ (restrictGaussian e x) := by
  unfold gaussianProbeTrace
  rw [probeMatrix_restrictGaussian, ← coordinateInclusion_sandwich]
  congr 1
  conv_lhs => rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Normalize a covariance by its own trace, with the ordinary total
real division convention. -/
def traceNormalized {K : Type*} [Fintype K] (M : Matrix K K ℂ) : Matrix K K ℂ :=
  M.trace.re⁻¹ • M

/-- A donor matrix and its opposite Gram yield identical laws of the
recipient readout. The equality holds for every fixed donor, including a
rank-deficient one, so it can be integrated without any measurable choice
of eigenbasis. -/
theorem compress_donor_probe_lintegral (a : ℕ) (e : J ↪ I) (B : Matrix I J ℂ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace (traceNormalized (B * Bᴴ)) x) ∂law (Fin a × I)) =
      ∫⁻ x, f (gaussianProbeTrace (traceNormalized (Bᴴ * B)) x) ∂law (Fin a × J) := by
  let W := coordinateInclusion e
  let S := CFC.sqrt (Bᴴ * B)
  have hS : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hSS : S * S = Bᴴ * B := by
    simpa only [S, pow_two] using CFC.sq_sqrt (Bᴴ * B) (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hG : (W * S)ᴴ * (W * S) = Bᴴ * B := by
    rw [Matrix.conjTranspose_mul, hS.eq]
    calc
      _ = S * (Wᴴ * W) * S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [coordinateInclusion_gram e, Matrix.mul_one, hSS]
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq B (W * S) hG.symm
  let V := (U : Matrix I I ℂ)
  have hRotate : Vᴴ * traceNormalized (B * Bᴴ) * V =
      W * traceNormalized (Bᴴ * B) * Wᴴ := by
    unfold traceNormalized
    rw [Matrix.trace_mul_comm B Bᴴ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hVV : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
    have hBB : B * Bᴴ = V * (W * (S * S) * Wᴴ) * Vᴴ := by
      rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq]
      simp only [V, Matrix.mul_assoc]
    rw [hBB, hSS]
    calc
      _ = (Vᴴ * V) * (W * (Bᴴ * B) * Wᴴ) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hVV, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = ∫⁻ x, f (gaussianProbeTrace (W * traceNormalized (Bᴴ * B) * Wᴴ)
        (gaussianRotateRows a U x)) ∂law (Fin a × I) := by
      simp_rw [← hRotate, V, gaussianProbeTrace_conjugate]
    _ = ∫⁻ x, f (gaussianProbeTrace (W * traceNormalized (Bᴴ * B) * Wᴴ) x) ∂law (Fin a × I) :=
      (gaussianRotateRows_measurePreserving a U).lintegral_comp (hf.comp (measurable_gaussianProbeTrace _))
    _ = _ := by
      simp_rw [W, probeTrace_restrictGaussian]
      exact (restrictGaussian_measurePreserving a e).lintegral_comp (hf.comp (measurable_gaussianProbeTrace _))


private theorem traceNormalized_scale {K : Type*} [Fintype K] (M : Matrix K K ℂ)
    {c : ℝ} (hc : 0 < c) : traceNormalized (c • M) = traceNormalized M := by
  unfold traceNormalized
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul, _root_.mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private theorem traceNormalized_kronecker {K L : Type*} [Fintype K] [Fintype L]
    {A : Matrix K K ℂ} {B : Matrix L L ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNormalized (A ⊗ₖ B) = traceNormalized A ⊗ₖ traceNormalized B := by
  have hAi := (Complex.nonneg_iff.mp hA.trace_nonneg).2
  have hBi := (Complex.nonneg_iff.mp hB.trace_nonneg).2
  unfold traceNormalized
  rw [Matrix.trace_kronecker, Complex.mul_re, ← hAi, ← hBi, zero_mul, sub_zero, _root_.mul_inv_rev]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.smul_apply, Matrix.kronecker_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Two actual donated covariances act on separate legs. A single
Gaussian compression replaces their joint density by the product of
the two opposite Grams. -/
theorem compress_two_donor_probe_lintegral (a : ℕ) (e : J ↪ I) (B₁ B₂ : Matrix I J ℂ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace
        (traceNormalized (B₁ * B₁ᴴ) ⊗ₖ traceNormalized (B₂ * B₂ᴴ)) x) ∂law (Fin a × (I × I))) =
      ∫⁻ x, f (gaussianProbeTrace
        (traceNormalized (B₁ᴴ * B₁) ⊗ₖ traceNormalized (B₂ᴴ * B₂)) x) ∂law (Fin a × (J × J)) := by
  have h := compress_donor_probe_lintegral a (e.prodMap e) (B₁ ⊗ₖ B₂) f hf
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    traceNormalized_kronecker (Matrix.posSemidef_self_mul_conjTranspose B₁)
      (Matrix.posSemidef_self_mul_conjTranspose B₂),
    traceNormalized_kronecker (Matrix.posSemidef_conjTranspose_mul_self B₁)
      (Matrix.posSemidef_conjTranspose_mul_self B₂)] using h

private def conjugateGaussian (K : Type*) [Fintype K] : Sample K ≃ₗᵢ[ℝ] Sample K :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : K × Fin 2 ↦
    if j.2 = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

private theorem coordinate_conjugateGaussian {K : Type*} [Fintype K] (x : Sample K) (k : K) :
    coordinate k (conjugateGaussian K x) = (starRingEnd ℂ) (coordinate k x) := by
  have h (j : Fin 2) : conjugateGaussian K x (k, j) = if j = 0 then x (k, j) else -x (k, j) := by
    by_cases hj : j = 0 <;> simp [conjugateGaussian, hj, LinearIsometryEquiv.piLpCongrRight_apply]
  rw [coordinate_apply, coordinate_apply]
  simp only [h, ite_true, one_ne_zero, ite_false, Complex.ofReal_neg, map_div₀,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The column array for the opposite Gram is the conjugate transpose
of the original two-row donor sample. -/
def oppositeDonorSample (D : ℕ) : Sample (Fin 2 × Fin D) ≃ₗᵢ[ℝ] Sample (Fin D × Fin 2) :=
  (reindexSample (Equiv.prodComm (Fin 2) (Fin D))).trans (conjugateGaussian _)

/-- Conjugation and index exchange preserve the full independent
standard Gaussian law of the sample. -/
theorem oppositeDonorSample_measurePreserving (D : ℕ) :
    MeasurePreserving (oppositeDonorSample D) (law (Fin 2 × Fin D)) (law (Fin D × Fin 2)) :=
  ⟨(oppositeDonorSample D).continuous.measurable, stdGaussian_map _⟩

/-- The original two physical rows expressed as a donor matrix from
its two-dimensional physical factor to the virtual leg. -/
def donorMatrix {D : ℕ} (y : Sample (Fin 2 × Fin D)) : Matrix (Fin D) (Fin 2) ℂ :=
  fun i j ↦ coordinate (j, i) y

/-- The normalized native donated density on the bond leg. -/
def donorDensity {D : ℕ} (y : Sample (Fin 2 × Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  traceNormalized (donorMatrix y * (donorMatrix y)ᴴ)

/-- The compressed spectral factor is the normalized Wishart density of
the conjugate-transposed donor, whose distribution is exact. -/
theorem donor_opposite_gram_eq_wishart {D : ℕ} (hD : 0 < D) (y : Sample (Fin 2 × Fin D)) :
    traceNormalized ((donorMatrix y)ᴴ * donorMatrix y) =
      normalizedGaussianWishart (oppositeDonorSample D y) := by
  have hp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hC (i : Fin D) (j : Fin 2) :
      coordinate (i, j) (oppositeDonorSample D y) = (starRingEnd ℂ) (coordinate (j, i) y) := by
    simp only [oppositeDonorSample, LinearIsometryEquiv.trans_apply, coordinate_conjugateGaussian,
      coordinate_reindexSample, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
  have hGram : gaussianProbeMatrix (oppositeDonorSample D y) =
      (D : ℝ)⁻¹ • ((donorMatrix y)ᴴ * donorMatrix y) := by
    ext i j
    simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, hC, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, donorMatrix, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.conj_conj]
  change _ = traceNormalized (gaussianProbeMatrix (oppositeDonorSample D y))
  rw [hGram, traceNormalized_scale _ (inv_pos.mpr hp)]

private def rankTwoInclusion {D : ℕ} (hD : 2 ≤ D) : Fin 2 ↪ Fin D :=
  ⟨Fin.castLE hD, fun _ _ h ↦ Fin.ext (congrArg (fun j : Fin D ↦ j.val) h)⟩

/-- On every frozen native one-gift sample, the recipient law reduces to
the rank-two normalized Wishart law. -/
theorem native_singleGift_conditional_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ)
    (y : Sample (Fin 2 × Fin D)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace (donorDensity y) x) ∂law (Fin a × Fin D)) =
      ∫⁻ x, f (gaussianProbeTrace (normalizedGaussianWishart (oppositeDonorSample D y)) x)
        ∂law (Fin a × Fin 2) := by
  rw [donorDensity, compress_donor_probe_lintegral a (rankTwoInclusion hD) _ f hf,
    donor_opposite_gram_eq_wishart (by omega)]

/-- On every frozen pair of native two-row donors, the recipient law
reduces to the product of their two rank-two Wishart factors. -/
theorem native_twoGift_conditional_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ)
    (y₁ y₂ : Sample (Fin 2 × Fin D)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace (donorDensity y₁ ⊗ₖ donorDensity y₂) x)
        ∂law (Fin a × (Fin D × Fin D))) =
      ∫⁻ x, f (gaussianProbeTrace
        (normalizedGaussianWishart (oppositeDonorSample D y₁) ⊗ₖ
          normalizedGaussianWishart (oppositeDonorSample D y₂)) x)
        ∂law (Fin a × (Fin 2 × Fin 2)) := by
  have h := compress_two_donor_probe_lintegral a (rankTwoInclusion hD)
    (donorMatrix y₁) (donorMatrix y₂) f hf
  rw [donor_opposite_gram_eq_wishart (by omega), donor_opposite_gram_eq_wishart (by omega)] at h
  exact h


private theorem measurable_probeMatrix {K : Type*} [Fintype K] {p : ℕ} (i j : K) :
    Measurable (fun x : Sample (Fin p × K) ↦ gaussianProbeMatrix x i j) := by
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
  fun_prop

private theorem measurable_traceNormalized {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    {M : Ω → Matrix K K ℂ} (hM : ∀ i j, Measurable (fun x ↦ M x i j)) (i j : K) :
    Measurable (fun x ↦ traceNormalized (M x) i j) := by
  have htrace : Measurable (fun x ↦ (M x).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun k _ ↦ hM k k)
  unfold traceNormalized
  simp only [Matrix.smul_apply]
  exact htrace.inv.smul (hM i j)

private theorem measurable_donorDensity {D : ℕ} (i j : Fin D) :
    Measurable (fun y : Sample (Fin 2 × Fin D) ↦ donorDensity y i j) := by
  unfold donorDensity
  apply measurable_traceNormalized
  intro k l
  simp only [donorMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, coordinate_apply]
  fun_prop

private theorem measurable_probeDensity_joint {Ω K : Type*} [MeasurableSpace Ω]
    [Fintype K] {p : ℕ} (ρ : Ω → Matrix K K ℂ)
    (hρ : ∀ i j, Measurable (fun y ↦ ρ y i j)) :
    Measurable (fun z : Ω × Sample (Fin p × K) ↦ gaussianProbeTrace (ρ z.1) z.2) := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun j _ ↦ ((hρ i j).comp measurable_fst).mul
      ((measurable_probeMatrix j i).comp measurable_snd))

/-- The normalized one-gift readout under independent original donor and
recipient Gaussians agrees with the readout of the two-dimensional
recipient and independent opposite-Wishart donor. -/
theorem native_singleGift_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Sample (Fin 2 × Fin D) × Sample (Fin a × Fin D),
      f (gaussianProbeTrace (donorDensity z.1) z.2)
        ∂(law (Fin 2 × Fin D)).prod (law (Fin a × Fin D))) =
      ∫⁻ z : Sample (Fin D × Fin 2) × Sample (Fin a × Fin 2),
        f (gaussianProbeTrace (normalizedGaussianWishart z.1) z.2)
          ∂(law (Fin D × Fin 2)).prod (law (Fin a × Fin 2)) := by
  let F (z : Sample (Fin 2 × Fin D) × Sample (Fin a × Fin D)) :=
    f (gaussianProbeTrace (donorDensity z.1) z.2)
  let G (z : Sample (Fin D × Fin 2) × Sample (Fin a × Fin 2)) :=
    f (gaussianProbeTrace (normalizedGaussianWishart z.1) z.2)
  have hF : Measurable F := hf.comp (measurable_probeDensity_joint donorDensity measurable_donorDensity)
  have hG : Measurable G := hf.comp (measurable_probeDensity_joint normalizedGaussianWishart
    (measurable_traceNormalized measurable_probeMatrix))
  change (∫⁻ z, F z ∂(law (Fin 2 × Fin D)).prod (law (Fin a × Fin D))) =
    ∫⁻ z, G z ∂(law (Fin D × Fin 2)).prod (law (Fin a × Fin 2))
  rw [lintegral_prod F hF.aemeasurable, lintegral_prod G hG.aemeasurable]
  calc
    _ = ∫⁻ y, (∫⁻ x, G (oppositeDonorSample D y, x) ∂law (Fin a × Fin 2)) ∂law (Fin 2 × Fin D) := by
      exact lintegral_congr fun y ↦ native_singleGift_conditional_lintegral hD a y f hf
    _ = _ := (oppositeDonorSample_measurePreserving D).lintegral_comp hG.lintegral_prod_right'

private theorem twoColumnTrace_ae_pos {a : ℕ} (ha : 0 < a) :
    ∀ᵐ x : Sample (Fin a × Fin 2) ∂law (Fin a × Fin 2), 0 < (gaussianProbeMatrix x).trace.re := by
  have hP := (measurePreserving_eval (fun _ : Fin 2 ↦ law (Fin a)) 0).comp
    (gaussianArrayColumns_measurePreserving a)
  have hX := hP.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos ha)
  filter_upwards [hX] with x hx
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨(0 : Fin 2), Finset.mem_univ _, ?_⟩
  · unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  · exact div_pos hx (by exact_mod_cast ha)

/-- The exact radius for the one-gift readout comes only from the
recipient's retained two columns. The donor remains trace normalized. -/
theorem singleGift_reduced_rpow_lintegral {D a : ℕ} (hD : 0 < D) (ha : 0 < a) (s : ℝ) :
    (∫⁻ z : Sample (Fin D × Fin 2) × Sample (Fin a × Fin 2),
      ENNReal.ofReal (gaussianProbeTrace (normalizedGaussianWishart z.1) z.2 ^ s)
        ∂(law (Fin D × Fin 2)).prod (law (Fin a × Fin 2))) =
      (∫⁻ x : Sample (Fin a × Fin 2), ENNReal.ofReal (gaussianWishartRadial x ^ s) ∂law (Fin a × Fin 2)) *
        ∫⁻ z : Sample (Fin D × Fin 2) × Sample (Fin a × Fin 2),
          ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ s)
            ∂(law (Fin D × Fin 2)).prod (law (Fin a × Fin 2)) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let _ : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let W (z : Sample (Fin D × Fin 2) × Sample (Fin a × Fin 2)) :=
    ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ s)
  let R (r : ℝ) := ENNReal.ofReal ((r ^ 2 / (2 * a * Fintype.card (Fin 2))) ^ s)
  have hW : Measurable W := (measurable_gaussianWishartAngular.pow_const _).ennreal_ofReal
  have hR : Measurable R := ((measurable_id'.pow_const (2 : ℕ)).div_const _ |>.pow_const s).ennreal_ofReal
  have hF := gaussianLaw_prod_radial_angular_lintegral (fun _ ↦ 1) R W measurable_const hR hW
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).1])
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).2])
  simp only [one_mul, lintegral_const, measure_univ, R, ← gaussianWishartRadial_eq_norm_sq] at hF
  rw [← hF]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (twoColumnTrace_ae_pos ha),
    gaussianWishartAngular_ae_pos (I := Fin 2) hD ha] with z hx hAngle
  have hr : 0 ≤ gaussianWishartRadial z.2 := div_nonneg hx.le (by positivity)
  unfold W
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr _), ← Real.mul_rpow hr hAngle.le]
  congr 2
  unfold gaussianWishartRadial gaussianWishartAngular gaussianWishartNormalizedProbe
  have hID : gaussianProbeTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) z.2 = (gaussianProbeMatrix z.2).trace.re := by
    simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hID]
  field_simp [hx.ne', show ((Fintype.card (Fin 2) : ℕ) : ℝ) ≠ 0 by simp]


open PEPSProofs.ReadoutBorn.EightDimerCertificate (partitions nodup_partitions ofFn_mem_partitions mem_partitions)

private def twoPartitionWeight (a b n : ℕ) (p : List ℕ) : ℚ :=
  let r := p[0]!
  let s := p[1]!
  ((n.factorial * (r + 1 - s) ^ 2 * a.ascFactorial r * (a - 1).ascFactorial s *
    b.ascFactorial r * (b - 1).ascFactorial s : ℕ) : ℚ) /
      (((r + 1).factorial * s.factorial : ℕ) : ℚ)

private def twoAngularMoment (a b n : ℕ) : ℚ :=
  ((partitions 2 n n).map (twoPartitionWeight a b n)).sum /
    (((a * 2).ascFactorial n * (b * 2).ascFactorial n : ℕ) : ℚ)

private theorem twoPartitionWeight_cast (a b n : ℕ) {p : Fin 2 → ℕ}
    (hp : p ∈ Partition.padded 2 n) :
    (twoPartitionWeight a b n (List.ofFn p) : ℝ) = wishartPartitionWeight a b p := by
  obtain ⟨hpOrd, hpSum⟩ := Partition.mem_padded.mp hp
  have hle : p 1 ≤ p 0 := hpOrd (by decide)
  have hPairs : Partition.rowPairs 2 = {(0, 1)} := by decide +kernel
  rw [show List.ofFn p = [p 0, p 1] by rfl]
  unfold twoPartitionWeight wishartPartitionWeight Partition.weylFormula Partition.hookFormula
  simp only [hPairs, Finset.prod_singleton, hpSum, Fin.prod_univ_two, Partition.shiftedPart]
  have h0 : [p 0, p 1][0]! = p 0 := by simp
  have h1 : [p 0, p 1][1]! = p 1 := by simp
  simp only [h0, h1]
  have hs : p 1 ≤ p 0 + 1 := by omega
  norm_num [Nat.cast_sub hs]
  ring

private theorem two_partition_sum_eq_list (a b n : ℕ) :
    (∑ p ∈ Partition.padded 2 n, wishartPartitionWeight a b p) =
      (((partitions 2 n n).map (twoPartitionWeight a b n)).sum : ℝ) := by
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ (nodup_partitions 2 n n)]
  refine Finset.sum_bij (fun p _ ↦ List.ofFn p) ?_ ?_ ?_ ?_
  · intro p hp
    exact List.mem_toFinset.mpr ((ofFn_mem_partitions p).mpr hp)
  · intro p _ q _ h
    exact List.ofFn_injective h
  · intro xs hx
    have hMem := List.mem_toFinset.mp hx
    have hlen := (mem_partitions.mp hMem).1
    let p (i : Fin 2) := xs.get (Fin.cast hlen.symm i)
    have he : List.ofFn p = xs := (List.ofFn_congr hlen xs.get).symm.trans (List.ofFn_get xs)
    exact ⟨p, (ofFn_mem_partitions p).mp (he.symm ▸ hMem), he⟩
  · intro p hp
    exact (twoPartitionWeight_cast a b n hp).symm

private abbrev GiftPair (a b : ℕ) := Sample (Fin a × Fin 2) × Sample (Fin b × Fin 2)

private abbrev giftPairLaw (a b : ℕ) : Measure (GiftPair a b) :=
  (law (Fin a × Fin 2)).prod (law (Fin b × Fin 2))

private def giftAngle {a b : ℕ} (z : GiftPair a b) : ℝ := gaussianWishartAngular z.1 z.2

/-- Integer angular moments for the original rank-two Wishart pair,
computed by the two-row Schur partition sum. -/
theorem twoAngularMoment_eq_lintegral {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    (∫⁻ z : GiftPair a b, ENNReal.ofReal ((giftAngle z / 2) ^ k) ∂giftPairLaw a b) =
      ENNReal.ofReal (twoAngularMoment a b k : ℝ) := by
  have h := gaussianWishartAngular_padded_nat_lintegral (by decide : 0 < 2) ha hb k
  simp only [Nat.cast_ofNat] at h
  change (∫⁻ z : GiftPair a b, ENNReal.ofReal ((giftAngle z / 2) ^ k) ∂giftPairLaw a b) = _ at h
  rw [h, two_partition_sum_eq_list, twoAngularMoment, Rat.cast_div, Rat.cast_natCast]

private theorem twoAngle_ae_pos {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ᵐ z : GiftPair a b ∂giftPairLaw a b, 0 < giftAngle z :=
  gaussianWishartAngular_ae_pos (by omega : 0 < a) (by omega : 0 < b)

private theorem twoAngle_measurable {a b : ℕ} : Measurable (giftAngle (a := a) (b := b)) :=
  measurable_gaussianWishartAngular

private theorem twoAngle_positive_integral {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    Integrable (fun z : GiftPair a b ↦ (giftAngle z / 2) ^ k) (giftPairLaw a b) ∧
      (∫ z : GiftPair a b, (giftAngle z / 2) ^ k ∂giftPairLaw a b) = (twoAngularMoment a b k : ℝ) := by
  let f (z : GiftPair a b) := (giftAngle z / 2) ^ k
  have hfm : Measurable f := (twoAngle_measurable.div_const _).pow_const _
  have hNN : 0 ≤ᵐ[giftPairLaw a b] f := (twoAngle_ae_pos ha hb).mono fun _ hz ↦
    pow_nonneg (div_nonneg hz.le (by norm_num)) _
  have h := twoAngularMoment_eq_lintegral ha hb k
  change (∫⁻ z, ENNReal.ofReal (f z) ∂giftPairLaw a b) = _ at h
  have hInt : Integrable f (giftPairLaw a b) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hfm.aestronglyMeasurable, h]
  refine ENNReal.toReal_ofReal ?_
  apply (Rat.cast_nonneg (K := ℝ)).mpr
  unfold twoAngularMoment
  refine div_nonneg ?_ (by positivity)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  unfold twoPartitionWeight
  positivity



open scoped Matrix.Norms.L2Operator
open PEPSProofs.ReadoutBorn.EightDimerCertificate (falling sqrtUpper)
open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff inverse_eightThird_le_taylor_twelve)

private def giftInverseTaylor (s : ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (inverseTaylorCoeff s j : ℝ) * (1 - x) ^ j

private def centeredMoment (a b k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (Nat.choose k j : ℚ) * (-2 : ℚ) ^ j * twoAngularMoment a b j).sum

private theorem center_expand (x : ℝ) (k : ℕ) :
    (1 - x) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (-2 : ℝ) ^ j * (x / 2) ^ j := by
  rw [show 1 - x = (-2 : ℝ) * (x / 2) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_pow, one_pow, mul_one]
  ring

/-- Exact moments of the centered original dimer angle, from the
rational partition sum followed by the binomial shift. -/
theorem centeredMoment_eq_integral {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    Integrable (fun z : GiftPair a b ↦ (1 - giftAngle z) ^ k) (giftPairLaw a b) ∧
      (∫ z : GiftPair a b, (1 - giftAngle z) ^ k ∂giftPairLaw a b) = (centeredMoment a b k : ℝ) := by
  let f (j : ℕ) (z : GiftPair a b) :=
    (Nat.choose k j : ℝ) * (-2 : ℝ) ^ j * (giftAngle z / 2) ^ j
  have hInt (j : ℕ) : Integrable (f j) (giftPairLaw a b) :=
    (twoAngle_positive_integral ha hb j).1.const_mul _
  have hEq (j : ℕ) : (∫ z, f j z ∂giftPairLaw a b) =
      (Nat.choose k j : ℝ) * (-2 : ℝ) ^ j * twoAngularMoment a b j := by
    unfold f
    rw [integral_const_mul, (twoAngle_positive_integral ha hb j).2]
  simp_rw [center_expand]
  change Integrable (fun z ↦ ∑ j ∈ Finset.range (k + 1), f j z) (giftPairLaw a b) ∧ _
  refine ⟨integrable_finsetSum _ fun j _ ↦ hInt j, ?_⟩
  change (∫ z, ∑ j ∈ Finset.range (k + 1), f j z ∂giftPairLaw a b) = _
  rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
  simp_rw [hEq]
  unfold centeredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_ofNat]

private theorem angle_le_two {a b : ℕ} (z : GiftPair a b) : giftAngle z ≤ 2 := by
  let τ := normalizedGaussianWishart z.1
  let B := gaussianProbeMatrix z.2
  have hZ := gaussianProbeMatrix_posSemidef z.1
  have hA : (normalizedGaussianWishart z.1).PosSemidef := by
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr ((Complex.nonneg_iff.mp hZ.trace_nonneg).1)) hZ.nonneg
  have hB := gaussianProbeMatrix_posSemidef z.2
  have hTrace : τ.trace.re ≤ 1 := by
    change (normalizedGaussianWishart z.1).trace.re ≤ 1
    rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_ne (gaussianProbeMatrix z.1).trace.re 0 with he | he
    · simp [he]
    · rw [inv_mul_cancel₀ he]
  have hNorm : ‖τ‖ ≤ 1 := hA.l2_opNorm_le_trace_re.trans hTrace
  have hNum : (τ * B).trace.re ≤ B.trace.re := by
    have hNormTrace := hB.norm_trace_mul_le τ
    rw [Matrix.trace_mul_comm] at hNormTrace
    exact (Complex.re_le_norm _).trans (hNormTrace.trans
      (mul_le_of_le_one_right ((Complex.nonneg_iff.mp hB.trace_nonneg).1) hNorm))
  unfold giftAngle gaussianWishartAngular gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul, Fintype.card_fin, Nat.cast_ofNat]
  change (2 : ℝ) * ((τ * B).trace.re / B.trace.re) ≤ 2
  have hRat : (τ * B).trace.re / B.trace.re ≤ 1 := by
    rcases ((Complex.nonneg_iff.mp hB.trace_nonneg).1).eq_or_lt with hz | hp
    · have hz' : B.trace.re = 0 := hz.symm
      rw [hz', div_zero]
      norm_num
    · exact (div_le_one₀ hp).mpr hNum
  linarith

private theorem falling_eq_descFactorial (p k : ℕ) : falling p k = p.descFactorial k := by
  rw [falling, Nat.descFactorial_eq_prod_range, ← List.toFinset_range,
    List.prod_toFinset (fun i ↦ p - i) List.nodup_range]

private theorem gamma_ratio_eq_falling {p k : ℕ} (hp : k < p) :
    Real.Gamma (p : ℝ) / Real.Gamma ((p : ℝ) - k) = (falling (p - 1) k : ℝ) := by
  have hp' : p = (p - 1) + 1 := by omega
  have hk : p - k = (p - 1 - k) + 1 := by omega
  have hR : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
  rw [← Nat.cast_sub hp.le, hk, Nat.cast_succ (p - 1 - k), hR,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, falling_eq_descFactorial]
  have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega)
  rw [div_eq_iff (by positivity : ((p - 1 - k).factorial : ℝ) ≠ 0)]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

private def betaUpper (b k : ℕ) : ℚ :=
  (falling (2 * b - 1) k : ℚ) / ((2 ^ k * falling (b - 1) k : ℕ) : ℚ)

private theorem betaUpper_nonneg (b k : ℕ) : 0 ≤ betaUpper b k := by
  unfold betaUpper
  positivity

private theorem betaUpper_eq_gamma {b k : ℕ} (hb : k < b) :
    (betaUpper b k : ℝ) =
      (2 : ℝ) ^ (-(k : ℝ)) * (Real.Gamma ((b : ℝ) - k) * Real.Gamma (b * 2 : ℕ) /
        (Real.Gamma b * Real.Gamma ((b * 2 : ℕ) - (k : ℝ)))) := by
  have hb7 : k < b * 2 := by omega
  have hz : 0 < (b : ℝ) - k := sub_pos.mpr (by exact_mod_cast hb)
  have hz7 : 0 < ((b * 2 : ℕ) : ℝ) - k := sub_pos.mpr (by exact_mod_cast hb7)
  have hG := gamma_ratio_eq_falling hb
  have hG7 := gamma_ratio_eq_falling hb7
  unfold betaUpper
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2]
  change (falling (b * 2 - 1) k : ℝ) / (2 ^ k * falling (b - 1) k) = _
  rw [← hG7, ← hG, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hb' : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  push_cast at hz7 ⊢
  field_simp [(Real.Gamma_pos_of_pos hz).ne', (Real.Gamma_pos_of_pos hz7).ne',
    (Real.Gamma_pos_of_pos hb').ne']

private theorem twoAngle_inverse_nat_le {a b k : ℕ} (ha : 0 < a) (hk : k < b) :
    Integrable (fun z : GiftPair a b ↦ (giftAngle z ^ k)⁻¹) (giftPairLaw a b) ∧
      (∫ z : GiftPair a b, (giftAngle z ^ k)⁻¹ ∂giftPairLaw a b) ≤ (betaUpper b k : ℝ) := by
  let g (z : GiftPair a b) := (giftAngle z ^ k)⁻¹
  have hg : Measurable g := (twoAngle_measurable.pow_const _).inv
  have hPos : ∀ᵐ z : GiftPair a b ∂giftPairLaw a b, 0 < giftAngle z :=
    gaussianWishartAngular_ae_pos (I := Fin 2) ha (by omega : 0 < b)
  have hNN : 0 ≤ᵐ[giftPairLaw a b] g := hPos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have hEq : (fun z : GiftPair a b ↦ ENNReal.ofReal (giftAngle z ^ (-(k : ℝ)))) =ᵐ[giftPairLaw a b]
      fun z ↦ ENNReal.ofReal (g z) := by
    filter_upwards [hPos] with z hz
    simp only [g, Real.rpow_neg hz.le, Real.rpow_natCast]
  have h := gaussianWishartAngular_inverse_nat_le (I := Fin 2) ha hk (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  change (∫⁻ z : GiftPair a b, ENNReal.ofReal (giftAngle z ^ (-(k : ℝ))) ∂giftPairLaw a b) ≤ _ at h
  rw [lintegral_congr_ae hEq, ← ENNReal.ofReal_mul (by positivity), ← betaUpper_eq_gamma hk] at h
  have hFinite : HasFiniteIntegral g (giftPairLaw a b) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable, hFinite⟩, ?_⟩
  have hBeta0 : (0 : ℝ) ≤ betaUpper b k := by exact_mod_cast betaUpper_nonneg b k
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable, ← ENNReal.toReal_ofReal hBeta0]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private def tailTerm (a b k : ℕ) : ℚ :=
  sqrtUpper (centeredMoment a b 24 * betaUpper b (2 * k))

private theorem angle_remainder_le {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 2 * k < b) :
    Integrable (fun z : GiftPair a b ↦ (1 - giftAngle z) ^ 12 * (giftAngle z ^ k)⁻¹)
      (giftPairLaw a b) ∧
    (∫ z : GiftPair a b, (1 - giftAngle z) ^ 12 * (giftAngle z ^ k)⁻¹ ∂giftPairLaw a b) ≤
      (tailTerm a b k : ℝ) := by
  let f (z : GiftPair a b) := (1 - giftAngle z) ^ (12 : ℕ)
  let g (z : GiftPair a b) := (giftAngle z ^ k)⁻¹
  have hf : Measurable f := (measurable_const.sub twoAngle_measurable).pow_const _
  have hg : Measurable g := (twoAngle_measurable.pow_const _).inv
  have hfLp : MemLp f 2 (giftPairLaw a b) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show 12 * 2 = 24 by decide] using (centeredMoment_eq_integral ha hb 24).1
  have hInv := twoAngle_inverse_nat_le (a := a) (by omega : 0 < a) hk
  have hgLp : MemLp g 2 (giftPairLaw a b) := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [g, ← inv_pow, ← pow_mul, Nat.mul_comm k 2] using hInv.1
  have hNN : 0 ≤ᵐ[giftPairLaw a b] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[giftPairLaw a b] g :=
    (twoAngle_ae_pos ha hb).mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNN hgNN
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [f, g, Real.rpow_ofNat, ← pow_mul, show (12 : ℕ) * 2 = 24 by decide,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound
  have hC := (centeredMoment_eq_integral ha hb 24).2
  have hC0 : 0 ≤ (centeredMoment a b 24 : ℝ) := by
    rw [← hC]
    exact integral_nonneg fun _ ↦ by positivity
  have hCQ : 0 ≤ centeredMoment a b 24 := by exact_mod_cast hC0
  refine ⟨hfLp.integrable_mul hgLp, hBound.trans ?_⟩
  rw [hC, ← Real.sqrt_mul hC0]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv.2 hC0)).trans ?_
  simpa only [Rat.cast_mul, tailTerm] using
    EightDimerCertificate.sqrt_le_sqrtUpper (mul_nonneg hCQ (betaUpper_nonneg b (2 * k)))

private def polynomial (a b : ℕ) : ℚ :=
  ((List.range 12).map fun j ↦ inverseTaylorCoeff (8 / 3) j * centeredMoment a b j).sum

private theorem polynomial_integral {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Integrable (fun z : GiftPair a b ↦ giftInverseTaylor (8 / 3) (giftAngle z)) (giftPairLaw a b) ∧
      (∫ z : GiftPair a b, giftInverseTaylor (8 / 3) (giftAngle z) ∂giftPairLaw a b) = (polynomial a b : ℝ) := by
  have hInt (j : ℕ) (hj : j ∈ Finset.range 12) :
      Integrable (fun z : GiftPair a b ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - giftAngle z) ^ j)
        (giftPairLaw a b) := (centeredMoment_eq_integral ha hb j).1.const_mul _
  unfold giftInverseTaylor
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, polynomial, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (centeredMoment_eq_integral ha hb j).2]
  simp only [Function.comp_apply, Rat.cast_mul]

/-- The explicit real upper bound for the angular inverse moment,
using degree eleven and the twenty-fourth centered moment. -/
def angularUpper (a b : ℕ) : ℚ :=
  polynomial a b + 1701 / 1000 * (tailTerm a b 3 + 12 * tailTerm a b 2 + 78 * tailTerm a b 1)

theorem oneGiftAngle_inverse_eightThird_le {a b : ℕ} (ha : 2 ≤ a) (hb : 7 ≤ b) :
    Integrable (fun z : GiftPair a b ↦ giftAngle z ^ (-(8 / 3 : ℝ))) (giftPairLaw a b) ∧
      (∫ z : GiftPair a b, giftAngle z ^ (-(8 / 3 : ℝ)) ∂giftPairLaw a b) ≤ (angularUpper a b : ℝ) := by
  have hb₂ : 2 ≤ b := by omega
  let μ := giftPairLaw a b
  let X (z : GiftPair a b) := giftAngle z
  let T (z : GiftPair a b) := giftInverseTaylor (8 / 3) (X z)
  let r (k : ℕ) (z : GiftPair a b) := (1 - X z) ^ 12 * (X z ^ k)⁻¹
  let R (z : GiftPair a b) := r 3 z + 12 * r 2 z + 78 * r 1 z
  let f (z : GiftPair a b) := X z ^ (-(8 / 3 : ℝ))
  have hT := polynomial_integral ha hb₂
  have h₁ := angle_remainder_le ha hb₂ (k := 1) (by omega)
  have h₂ := angle_remainder_le ha hb₂ (k := 2) (by omega)
  have h₃ := angle_remainder_le ha hb₂ (k := 3) (by omega)
  have hR : Integrable R μ := (h₃.1.add (h₂.1.const_mul _)).add (h₁.1.const_mul _)
  have hRest : Integrable (fun z ↦ T z + 1701 / 1000 * R z) μ := hT.1.add (hR.const_mul _)
  have hf : Measurable f := twoAngle_measurable.pow_const _
  have hf0 : 0 ≤ᵐ[μ] f := (twoAngle_ae_pos ha hb₂).mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hBound : ∀ᵐ z ∂μ, f z ≤ T z + 1701 / 1000 * R z := by
    filter_upwards [twoAngle_ae_pos ha hb₂] with z hz
    have h : X z ^ (-(8 / 3 : ℝ)) ≤ T z +
        1701 / 1000 * ((1 - X z) ^ 12 * ((X z ^ 3)⁻¹ + 12 * (X z ^ 2)⁻¹ + 78 * (X z)⁻¹)) :=
      inverse_eightThird_le_taylor_twelve hz ((angle_le_two z).trans (by norm_num))
    convert h using 1
    unfold R r
    rw [pow_one]
    ring
  have hfInt : Integrable f μ := hRest.mono' hf.aestronglyMeasurable (by
    filter_upwards [hf0, hBound] with z hNN hle
    rwa [Real.norm_of_nonneg hNN])
  refine ⟨hfInt, ?_⟩
  calc
    _ ≤ ∫ z, T z + 1701 / 1000 * R z ∂μ := integral_mono_ae hfInt hRest hBound
    _ = (polynomial a b : ℝ) +
          (1701 / 1000 : ℝ) * ((∫ z, r 3 z ∂μ) + 12 * (∫ z, r 2 z ∂μ) + 78 * ∫ z, r 1 z ∂μ) := by
      rw [integral_add hT.1 (hR.const_mul _), integral_const_mul, hT.2]
      have hI₃ : Integrable (r 3) μ := h₃.1
      have hI₂ : Integrable (fun z ↦ 12 * r 2 z) μ := h₂.1.const_mul _
      have hI₁ : Integrable (fun z ↦ 78 * r 1 z) μ := h₁.1.const_mul _
      have hI₃₂ : Integrable (fun z ↦ r 3 z + 12 * r 2 z) μ := hI₃.add hI₂
      unfold R
      rw [integral_add hI₃₂ hI₁, integral_add hI₃ hI₂, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      simp only [angularUpper, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      gcongr
      · exact h₃.2
      · exact h₂.2
      · exact h₁.2




open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ radialMajorantQ_cast)

set_option maxHeartbeats 0 in
private theorem oneGift_cubes_checked (i : Fin 3) (hi : i.val ≤ 1) :
    let b : CheckerboardSevenBlock := .inl i
    radialMajorantQ (b.rows * 2) * angularUpper 7 b.rows ^ 3 ≤ checkerboardSevenInverseEndpoint b 1 ^ 3 := by
  fin_cases i <;> first | (exfalso; exact (by decide : ¬ _ ≤ 1) hi) | decide +kernel

/-- The two legal one-gift singleton rows meet their original rounded
endpoints under independent native Gaussian donor and recipient draws. -/
theorem native_singleGift_endpoint (i : Fin 3) (hi : i.val ≤ 1) :
    let b : CheckerboardSevenBlock := .inl i
    (∫⁻ z : Sample (Fin 2 × Fin 7) × Sample (Fin b.rows × Fin 7),
        ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1) z.2 ^ (-(8 / 3 : ℝ)))
        ∂(law (Fin 2 × Fin 7)).prod (law (Fin b.rows × Fin 7))) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint b 1 : ℝ) := by
  dsimp only
  let b : CheckerboardSevenBlock := .inl i
  let a := b.rows
  let R := checkerboardSevenRadialMoment (a * 2 : ℕ) (8 / 3)
  let A : ℝ := angularUpper 7 a
  let p : ℝ := checkerboardSevenInverseEndpoint b 1
  have ha : 7 ≤ a := by
    fin_cases i <;> norm_num [a, b, CheckerboardSevenBlock.rows,
      CheckerboardSevenBlock.blackCount, CheckerboardSevenBlock.firstEarlier]
  have hRshape : (14 : ℝ) ≤ ((a * 2 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ a * 2 by omega)
  have hRpos : (0 : ℝ) < ((a * 2 : ℕ) : ℝ) := by linarith
  have hRsub : (0 : ℝ) < ((a * 2 : ℕ) : ℝ) - 8 / 3 := by linarith
  have hR0 : 0 ≤ R := by
    unfold R checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos hRpos, Real.Gamma_pos_of_pos hRsub]
  have hAngle := oneGiftAngle_inverse_eightThird_le (a := 7) (by decide) ha
  have hNN : 0 ≤ᵐ[giftPairLaw 7 a] fun z : GiftPair 7 a ↦ giftAngle z ^ (-(8 / 3 : ℝ)) :=
    (twoAngle_ae_pos (a := 7) (b := a) (by decide) (by omega)).mono fun _ hz ↦ Real.rpow_nonneg hz.le _
  have hA0 : 0 ≤ A := (integral_nonneg_of_ae hNN).trans hAngle.2
  have hAngleL : (∫⁻ z : GiftPair 7 a, ENNReal.ofReal (giftAngle z ^ (-(8 / 3 : ℝ))) ∂giftPairLaw 7 a) ≤
      ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAngle.1 hNN]
    exact ENNReal.ofReal_le_ofReal hAngle.2
  have hp : 0 ≤ p := by unfold p checkerboardSevenInverseEndpoint; positivity
  have hQ := show (radialMajorantQ (a * 2) * angularUpper 7 a ^ 3 : ℝ) ≤
      ((checkerboardSevenInverseEndpoint b 1 : ℚ) : ℝ) ^ 3 by exact_mod_cast oneGift_cubes_checked i hi
  have hQ' : checkerboardSevenRadialMajorant (a * 2 : ℕ) * A ^ 3 ≤ p ^ 3 := by
    simpa only [Rat.cast_mul, radialMajorantQ_cast, Rat.cast_pow] using hQ
  have hMoment : R * A ≤ p := by
    have h3 : (R * A) ^ 3 ≤ p ^ 3 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (checkerboardSeven_radial_cube_le_majorant hRshape)
        (pow_nonneg hA0 _)).trans hQ'
    by_contra! hlt
    exact (not_lt_of_ge h3) (pow_lt_pow_left₀ hlt hp (by decide : 3 ≠ 0))
  have hRad : (∫⁻ x : Sample (Fin a × Fin 2),
        ENNReal.ofReal (gaussianWishartRadial x ^ (-(8 / 3 : ℝ))) ∂law (Fin a × Fin 2)) =
      ENNReal.ofReal R := by
    have hd : 0 < a * Fintype.card (Fin 2) := by simp only [Fintype.card_fin]; omega
    have hs : 0 < ((a * Fintype.card (Fin 2) : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
      rw [Fintype.card_fin]
      linarith
    rw [gaussianWishartRadial_rpow_lintegral hd hs]
    simp only [Fintype.card_fin, neg_neg, ← sub_eq_add_neg, R, checkerboardSevenRadialMoment, mul_div_assoc]
  let f (x : ℝ) := ENNReal.ofReal (x ^ (-(8 / 3 : ℝ)))
  have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
  change (∫⁻ z : Sample (Fin 2 × Fin 7) × Sample (Fin a × Fin 7),
      f (gaussianProbeTrace (donorDensity z.1) z.2)
        ∂(law (Fin 2 × Fin 7)).prod (law (Fin a × Fin 7))) ≤ ENNReal.ofReal p
  rw [native_singleGift_lintegral (by decide : 2 ≤ 7) a f hf]
  unfold f
  rw [singleGift_reduced_rpow_lintegral (by decide : 0 < 7) (by omega : 0 < a) (-(8 / 3 : ℝ)), hRad]
  refine (mul_le_mul' le_rfl hAngleL).trans ?_
  rw [← ENNReal.ofReal_mul hR0]
  exact ENNReal.ofReal_le_ofReal hMoment

private abbrev donorPairLaw (D K : ℕ) : Measure (Sample (Fin D × Fin K) × Sample (Fin D × Fin K)) :=
  (law (Fin D × Fin K)).prod (law (Fin D × Fin K))

private def nativePairProbe {D a : ℕ}
    (z : (Sample (Fin 2 × Fin D) × Sample (Fin 2 × Fin D)) × Sample (Fin a × (Fin D × Fin D))) : ℝ :=
  gaussianProbeTrace (donorDensity z.1.1 ⊗ₖ donorDensity z.1.2) z.2

private def smallPairProbe {D a : ℕ}
    (z : (Sample (Fin D × Fin 2) × Sample (Fin D × Fin 2)) × Sample (Fin a × (Fin 2 × Fin 2))) : ℝ :=
  gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ normalizedGaussianWishart z.1.2) z.2

private theorem measurable_nativePairProbe (D a : ℕ) : Measurable (nativePairProbe (D := D) (a := a)) := by
  refine measurable_probeDensity_joint (p := a)
    (fun y : Sample (Fin 2 × Fin D) × Sample (Fin 2 × Fin D) ↦ donorDensity y.1 ⊗ₖ donorDensity y.2) ?_
  rintro ⟨i, k⟩ ⟨j, l⟩
  exact ((measurable_donorDensity i j).comp measurable_fst).mul
    ((measurable_donorDensity k l).comp measurable_snd)

private theorem measurable_smallPairProbe (D a : ℕ) : Measurable (smallPairProbe (D := D) (a := a)) := by
  refine measurable_probeDensity_joint (p := a)
    (fun y : Sample (Fin D × Fin 2) × Sample (Fin D × Fin 2) ↦
      normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2) ?_
  rintro ⟨i, k⟩ ⟨j, l⟩
  exact ((measurable_traceNormalized measurable_probeMatrix i j).comp measurable_fst).mul
    ((measurable_traceNormalized measurable_probeMatrix k l).comp measurable_snd)

/-- Two independent Gaussian gifts and an independent recipient reduce
to the product of two independent rank-two Wishart densities and a
four-column Gaussian recipient. -/
theorem native_twoGift_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (nativePairProbe z) ∂(donorPairLaw 2 D).prod (law (Fin a × (Fin D × Fin D)))) =
      ∫⁻ z, f (smallPairProbe z) ∂(donorPairLaw D 2).prod (law (Fin a × (Fin 2 × Fin 2))) := by
  have hF : Measurable (fun z ↦ f (nativePairProbe (D := D) (a := a) z)) :=
    hf.comp (measurable_nativePairProbe D a)
  have hG : Measurable (fun z ↦ f (smallPairProbe (D := D) (a := a) z)) :=
    hf.comp (measurable_smallPairProbe D a)
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hG.aemeasurable]
  calc
    _ = ∫⁻ y, (∫⁻ x, f (smallPairProbe ((oppositeDonorSample D y.1, oppositeDonorSample D y.2), x))
          ∂law (Fin a × (Fin 2 × Fin 2))) ∂donorPairLaw 2 D := by
      exact lintegral_congr fun y ↦ native_twoGift_conditional_lintegral hD a y.1 y.2 f hf
    _ = _ := ((oppositeDonorSample_measurePreserving D).prod
      (oppositeDonorSample_measurePreserving D)).lintegral_comp hG.lintegral_prod_right'

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
