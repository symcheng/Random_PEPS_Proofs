import PEPSProofs.ReadoutDeletionEightDimerPair
import PEPSProofs.ReadoutDeletionEightDimerTariff

/-! Identification of the pure dimer with the original circular
Gaussian Frobenius product. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ENNReal Matrix BigOperators MatrixOrder ComplexOrder ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def dimerConj {I : Type*} [Fintype I] : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I where
  toFun x := WithLp.toLp 2 fun i ↦ conj (x i)
  invFun x := WithLp.toLp 2 fun i ↦ conj (x i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    simp [Complex.real_smul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp

private theorem sampleEquiv_apply_scale {I : Type*} [Fintype I] (x : Sample I) (i : I) :
    sampleEquiv x i = (Real.sqrt 2 : ℂ) * coordinate i x := by
  have h := congrFun (coordinate_eq x) i
  rw [Pi.smul_apply, smul_eq_mul] at h
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  rw [h, ← mul_assoc, mul_inv_cancel₀ hS, one_mul]

private theorem readoutPure_norm_sq {I J K R : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (J × K)) :
    ‖readoutDimerPureVector ψ.ofLp c x y‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ i, ∑ j, ‖∑ k, x (i, k) * y (j, k)‖ ^ 2 := by
  let w (i : I) (j : J) := ∑ k, x (i, k) * y (j, k)
  have hEntry (i : I) (j : J) (r : R) :
      readoutDimerPureVector ψ.ofLp c x y (i, j, r) = ψ r * c * w i j := by
    simp only [readoutDimerPureVector, PiLp.toLp_apply, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hN : ∑ r, ‖ψ r‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hEntry, norm_mul, mul_pow, ← Finset.sum_mul, hN, one_mul, ← Finset.mul_sum]
  rfl

/-- The normalization converts the real-standard Gaussian vectors to
circular complex unit-variance tensors and includes the internal
bond and the two trace dimensions. -/
def readoutDimerScale (a b D : ℕ) : ℂ :=
  ((Real.sqrt (4 * a * b * D))⁻¹ : ℝ)

private theorem pureDimerFrobenius_transport {a b D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    {R : Type*} [Fintype R] (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1)
    (x : Sample (Fin a × Fin D)) (y : Sample (Fin b × Fin D)) :
    ‖readoutDimerPureVector ψ.ofLp (readoutDimerScale a b D) (dimerConj (sampleEquiv x)) (sampleEquiv y)‖ ^ 2 =
      gaussianDimerFrobenius x y := by
  have hcR : 0 ≤ 4 * (a : ℝ) * b * D := by positivity
  have hC : ‖readoutDimerScale a b D‖ ^ 2 = (4 * (a : ℝ) * b * D)⁻¹ := by
    rw [readoutDimerScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hcR]
  have hP (i : Fin a) (j : Fin b) :
      (∑ k : Fin D, dimerConj (sampleEquiv x) (i, k) * sampleEquiv y (j, k)) =
        (2 : ℂ) * ∑ k, conj (coordinate (i, k) x) * coordinate (j, k) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change conj (sampleEquiv x (i, k)) * sampleEquiv y (j, k) = _
    rw [sampleEquiv_apply_scale, sampleEquiv_apply_scale, map_mul, Complex.conj_ofReal]
    have hS : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    linear_combination (conj (coordinate (i, k) x) * coordinate (j, k) y) * hS
  rw [readoutPure_norm_sq ψ hψ, hC]
  simp_rw [hP, norm_mul, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
  change (4 * (a : ℝ) * b * D)⁻¹ *
    (2 ^ (2 : ℕ) * ∑ i : Fin a, ∑ j : Fin b,
      ‖∑ k : Fin D, conj (coordinate (i, k) x) * coordinate (j, k) y‖ ^ 2) =
    (∑ i : Fin a, ∑ j : Fin b,
      Complex.normSq (∑ k : Fin D, conj (coordinate (i, k) x) * coordinate (j, k) y)) /
      ((a : ℝ) * b * Fintype.card (Fin D))
  simp_rw [Complex.normSq_eq_norm_sq, Fintype.card_fin]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp [ha', hb', hD']
  norm_num

theorem gaussianDimerFrobenius_ae_pos {a b D : ℕ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) :
    ∀ᵐ z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D) ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D)),
      0 < gaussianDimerFrobenius z.1 z.2 := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  filter_upwards [gaussianWishartAngular_ae_pos (I := Fin D) ha hb] with z hz
  have hx : 0 < (gaussianProbeMatrix z.1).trace.re := by
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef z.1).trace_nonneg).1 ?_
    intro hx
    simp [gaussianWishartAngular, gaussianWishartNormalizedProbe, normalizedGaussianWishart,
      ← hx, gaussianProbeTrace] at hz
  have hy : 0 < (gaussianProbeMatrix z.2).trace.re := by
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef z.2).trace_nonneg).1 ?_
    intro hy
    simp [gaussianWishartAngular, gaussianWishartNormalizedProbe, gaussianProbeTrace, ← hy] at hz
  rw [gaussianDimerFrobenius_eq_radial_mul_angular _ _ ha hb (by simpa using hD) hx hy]
  exact mul_pos (mul_pos (div_pos hx (by positivity)) (div_pos hy (by positivity))) hz

/-- The pure-exterior bilinear Gaussian moment is exactly the native
Frobenius moment, with all scalar normalizations included. -/
theorem readoutDimerPureMoment_eq_Frobenius {a b D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r)
    {R : Type*} [Fintype R] (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (Fin a × Fin D) × EuclideanSpace ℂ (Fin b × Fin D),
      readoutInverseEnergy r (‖readoutDimerPureVector ψ.ofLp (readoutDimerScale a b D) z.1 z.2‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) =
      ∫⁻ z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D),
        ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-r)) ∂(law _).prod (law _) := by
  let eX : Sample (Fin a × Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin a × Fin D) :=
    sampleEquiv.trans dimerConj
  let eY : Sample (Fin b × Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin b × Fin D) :=
    sampleEquiv
  have hX : MeasurePreserving eX (law _) (stdGaussian _) :=
    ((show MeasurePreserving (dimerConj (I := Fin a × Fin D)) (stdGaussian _) (stdGaussian _) from
      ⟨dimerConj.continuous.measurable, stdGaussian_map _⟩).comp
      ⟨sampleEquiv.continuous.measurable, law_map_sampleEquiv⟩)
  have hY : MeasurePreserving eY (law _) (stdGaussian _) :=
    ⟨eY.continuous.measurable, law_map_sampleEquiv⟩
  let F (z : EuclideanSpace ℂ (Fin a × Fin D) × EuclideanSpace ℂ (Fin b × Fin D)) :=
    readoutInverseEnergy r (‖readoutDimerPureVector ψ.ofLp (readoutDimerScale a b D) z.1 z.2‖ ^ 2)
  have hM : Measurable F := by
    apply (measurable_readoutInverseEnergy r).comp
    simp only [EuclideanSpace.norm_sq_eq, readoutDimerPureVector]
    refine Finset.measurable_fun_sum _ fun o _ ↦ (Measurable.norm ?_).pow_const _
    exact Finset.measurable_fun_sum _ fun k _ ↦ by fun_prop
  change (∫⁻ z, F z ∂(stdGaussian _).prod (stdGaussian _)) = _
  rw [← (hX.prod hY).lintegral_comp hM]
  apply lintegral_congr_ae
  filter_upwards [gaussianDimerFrobenius_ae_pos ha hb hD] with z hz
  change readoutInverseEnergy r
    (‖readoutDimerPureVector ψ.ofLp (readoutDimerScale a b D) (dimerConj (sampleEquiv z.1)) (sampleEquiv z.2)‖ ^ 2) = _
  rw [pureDimerFrobenius_transport ha hb hD ψ hψ, readoutInverseEnergy_of_pos hr hz]

/-- The six-dimensional dimer charge holds for a fixed arbitrary
unit exterior across both Gaussian leg groups. -/
theorem readoutDimerMoment_core_tariff {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    {E F R : Type*} [Fintype E] [Fintype F] [Fintype R]
    [DecidableEq E] [DecidableEq F] [DecidableEq R]
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) :
    (∫⁻ z : EuclideanSpace ℂ (F × (Fin (2 * 6 ^ j) × Fin 6)) ×
        EuclideanSpace ℂ (E × (Fin (2 * 6 ^ i) × Fin 6)),
      readoutInverseEnergy (8 / 3)
        (‖readoutDimerVector ψ.ofLp (readoutDimerScale (2 * 6 ^ i) (2 * 6 ^ j) 6) z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ) := by
  let a := 2 * 6 ^ i
  let b := 2 * 6 ^ j
  let μ := (law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))
  let bound := ∫⁻ z : Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6),
    ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3) : ℝ)) ∂μ
  have hPure (φ : EuclideanSpace ℂ R) (hφ : ‖φ‖ = 1) :
      (∫⁻ z : EuclideanSpace ℂ (Fin a × Fin 6) × EuclideanSpace ℂ (Fin b × Fin 6),
        readoutInverseEnergy (8 / 3) (‖readoutDimerPureVector φ.ofLp (readoutDimerScale a b 6) z.1 z.2‖ ^ 2)
        ∂(stdGaussian _).prod (stdGaussian _)) ≤ bound := by
    exact (readoutDimerPureMoment_eq_Frobenius
      (by unfold a; positivity) (by unfold b; positivity)
      (by decide : 0 < (6 : ℕ)) (by norm_num) φ hφ).le
  exact (ENNReal.rpow_le_rpow
    (readoutDimerMoment_le_pure (by norm_num) ψ hψ (readoutDimerScale a b 6) bound hPure)
    (by norm_num)).trans (EightDimerCertificate.inverseFrobenius_core_tariff hi hij hj)

end PEPSProofs.ReadoutBorn
