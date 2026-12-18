import PEPSProofs.CheckerboardSevenTwoGiftEndpoint
import PEPSProofs.ReadoutDeletionEightWishartWick
import QICLean.Representation.WeylCharacter
import QICLean.Representation.TensorPowerRpow

/-! Normalized Gaussian covariance tensor moments for the internal leg
of a checkerboard dimer with donated directions. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open TensorPower PermutationRepresentation
open scoped ENNReal BigOperators Matrix ComplexOrder MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem gaussian_radial_mul_angular_real_integral_of_nonneg
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {R : ℝ → ℝ}
    (hR : Measurable R) (hR₀ : ∀ r, 0 ≤ R r) (hRi : Integrable (fun x ↦ R ‖x‖) (law I))
    {A : Sample I → ℝ} (hA : Measurable A) (hA₀ : ∀ x, 0 ≤ A x) (hAi : Integrable A (law I))
    (hScale : ∀ (r : ℝ), 0 < r → ∀ x, A (r • x) = A x) :
    Integrable (fun x ↦ R ‖x‖ * A x) (law I) ∧
      (∫ x, R ‖x‖ * A x ∂law I) = (∫ x, R ‖x‖ ∂law I) * (∫ x, A x ∂law I) := by
  let F (x : Sample I) := R ‖x‖ * A x
  have hF : Measurable F := (hR.comp continuous_norm.measurable).mul hA
  have hF₀ (x : Sample I) : 0 ≤ F x := mul_nonneg (hR₀ _) (hA₀ x)
  have hL := gaussianLaw_radial_angular_lintegral (fun r ↦ ENNReal.ofReal (R r))
    (fun x ↦ ENNReal.ofReal (A x)) hR.ennreal_ofReal hA.ennreal_ofReal
    (fun r hr x ↦ congrArg ENNReal.ofReal (hScale r hr x))
  simp only [← ENNReal.ofReal_mul (hR₀ _)] at hL
  change (∫⁻ x, ENNReal.ofReal (F x) ∂law I) = _ at hL
  rw [← ofReal_integral_eq_lintegral_ofReal hRi (ae_of_all _ fun x ↦ hR₀ ‖x‖),
    ← ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA₀),
    ← ENNReal.ofReal_mul (integral_nonneg fun x ↦ hR₀ ‖x‖)] at hL
  have hFi : Integrable F (law I) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    simp_rw [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal (hF₀ _)]
    rw [hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hFi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF₀)] at hL
  have hEq := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_ofReal (integral_nonneg hF₀), ENNReal.toReal_ofReal
    (mul_nonneg (integral_nonneg fun x ↦ hR₀ ‖x‖) (integral_nonneg hA₀))] at hEq
  exact hEq

/-- The trace of the covariance tensor power against a permutation of
the copies. A permutation of cycle lengths `λ` reads the product of
the ordinary covariance traces at the powers listed in `λ`. -/
def wishartPermutationTrace {D k : ℕ} (σ : Equiv.Perm (Fin k)) (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (permOp (copyPerm (Fin D) k) σ * tensorPow A).trace.re

/-- Conjugating the covariance by a unitary leaves every mixed trace
moment observable unchanged. -/
theorem wishartPermutationTrace_conjugate {D k : ℕ}
    (σ : Equiv.Perm (Fin k)) (A : Matrix (Fin D) (Fin D) ℂ) (U : Matrix.unitaryGroup (Fin D) ℂ) :
    wishartPermutationTrace σ ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * A * U.val) =
      wishartPermutationTrace σ A := by
  let P := permOp (copyPerm (Fin D) k) σ
  let V := tensorPow (k := k) U.val
  let W := tensorPow (k := k) U.valᴴ
  let B := tensorPow (k := k) A
  have hV : V * W = 1 := by
    unfold V W
    have hU := Unitary.coe_mul_star_self U
    change U.val * star U.val = 1 at hU
    rw [← tensorPow_mul, ← Matrix.star_eq_conjTranspose, hU, tensorPow_one]
  have hComm : V * P = P * V := (commute_permOp_copyPerm_tensorPow U.val σ).eq.symm
  unfold wishartPermutationTrace
  rw [tensorPow_mul, tensorPow_mul]
  change (P * (W * B * V)).trace.re = (P * B).trace.re
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * (W * B)) V,
    ← Matrix.mul_assoc V P (W * B), hComm, Matrix.mul_assoc P V,
    ← Matrix.mul_assoc V W B, hV, Matrix.one_mul]

/-- On diagonal matrices it is the weighted sum of the column labels
fixed by the copy permutation. -/
theorem wishartPermutationTrace_diagonal {D k : ℕ} (σ : Equiv.Perm (Fin k)) (w : Fin D → ℝ) :
    wishartPermutationTrace σ (Matrix.diagonal fun j ↦ (w j : ℂ)) =
      ∑ f : Fin k → Fin D, if copyPerm (Fin D) k σ f = f then ∏ j, w (f j) else 0 := by
  unfold wishartPermutationTrace
  rw [tensorPow_diagonal, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, permOp_apply_apply]
  split_ifs <;> simp [← Complex.ofReal_prod]

theorem wishartPermutationTrace_nonneg {D k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) :
    0 ≤ wishartPermutationTrace σ A := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hD := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hD
  have hDiag : U.valᴴ * A * U.val = Matrix.diagonal (fun j ↦ (hA.isHermitian.eigenvalues j : ℂ)) := hD
  rw [← wishartPermutationTrace_conjugate σ A U, hDiag, wishartPermutationTrace_diagonal]
  refine Finset.sum_nonneg fun f _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ ↦ hA.eigenvalues_nonneg (f j)
  · exact le_rfl

theorem wishartPermutationTrace_raw_integral {D b k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Integrable (fun x : Sample (Fin b × Fin D) ↦ wishartPermutationTrace σ (gaussianProbeMatrix x))
      (law (Fin b × Fin D)) ∧
    (∫ x : Sample (Fin b × Fin D), wishartPermutationTrace σ (gaussianProbeMatrix x) ∂law (Fin b × Fin D)) =
      (((b : ℂ)⁻¹) ^ k * (permOp (copyPerm (Fin D) k) σ *
        groupAlgebraRep (copyPerm (Fin D) k) (fixSum b k)).trace).re := by
  let P := permOp (copyPerm (Fin D) k) σ
  let F (u v : Fin k → Fin D) (x : Sample (Fin b × Fin D)) :=
    P u v * tensorPow (gaussianProbeMatrix x) v u
  have hI (u v : Fin k → Fin D) : Integrable (F u v) (law (Fin b × Fin D)) :=
    (gaussianProbeMatrix_tensorPow_integrable v u).const_mul _
  have hInt : Integrable (fun x ↦ ∑ u, ∑ v, F u v x) (law (Fin b × Fin D)) :=
    integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hI u v
  have hEq (x : Sample (Fin b × Fin D)) :
      wishartPermutationTrace σ (gaussianProbeMatrix x) = (∑ u, ∑ v, F u v x).re := rfl
  simp_rw [hEq]
  refine ⟨hInt.re, ?_⟩
  change (∫ x, RCLike.re (∑ u, ∑ v, F u v x) ∂law (Fin b × Fin D)) = _
  rw [integral_re hInt]
  rw [integral_finsetSum _ (fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hI u v)]
  simp_rw [integral_finsetSum _ (fun v _ ↦ hI _ v)]
  unfold F
  simp_rw [integral_const_mul, gaussianProbeMatrix_tensorPow_integral, ← mul_assoc, mul_comm (P _ _),
    mul_assoc, ← Finset.mul_sum]
  rfl

theorem wishartPermutationTrace_le_trace_pow {D k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) :
    wishartPermutationTrace σ A ≤ A.trace.re ^ k := by
  let U := hA.isHermitian.eigenvectorUnitary
  let w := hA.isHermitian.eigenvalues
  have hD := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hD
  have hTrace : A.trace.re = ∑ i, w i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  have hDiag : U.valᴴ * A * U.val = Matrix.diagonal (fun j ↦ (w j : ℂ)) := hD
  rw [← wishartPermutationTrace_conjugate σ A U, hDiag, wishartPermutationTrace_diagonal, hTrace]
  calc
    _ ≤ ∑ f : Fin k → Fin D, ∏ j, w (f j) := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      split_ifs
      · rfl
      · exact Finset.prod_nonneg fun j _ ↦ hA.eigenvalues_nonneg (f j)
    _ = _ := by rw [← Fintype.prod_sum]; simp

private theorem wishartPermutationTrace_real_smul {D k : ℕ} (σ : Equiv.Perm (Fin k))
    (r : ℝ) (A : Matrix (Fin D) (Fin D) ℂ) :
    wishartPermutationTrace σ (r • A) = r ^ k * wishartPermutationTrace σ A := by
  have hT : tensorPow (k := k) (r • A) = (r ^ k) • tensorPow A := by
    ext x y
    simp only [tensorPow_apply, Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  rw [wishartPermutationTrace, hT, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, wishartPermutationTrace]

private theorem normalizedWishartForDimer_psd {b D : ℕ} (x : Sample (Fin b × Fin D)) :
    (normalizedGaussianWishart x).PosSemidef := by
  have h := gaussianProbeMatrix_posSemidef x
  rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg

private theorem normalizedWishartForDimer_trace_re_le_one {b D : ℕ} (x : Sample (Fin b × Fin D)) :
    (normalizedGaussianWishart x).trace.re ≤ 1 := by
  rw [normalizedGaussianWishart, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rcases eq_or_ne (gaussianProbeMatrix x).trace.re 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

private theorem measurable_wishartPermutationTrace_normalized {D b k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable (fun x : Sample (Fin b × Fin D) ↦ wishartPermutationTrace σ (normalizedGaussianWishart x)) := by
  have hEntry (i j : Fin D) : Measurable (fun x : Sample (Fin b × Fin D) ↦ gaussianProbeMatrix x i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hTrace : Measurable (fun x : Sample (Fin b × Fin D) ↦ (gaussianProbeMatrix x).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hEntry i i)
  have hNorm (i j : Fin D) : Measurable (fun x : Sample (Fin b × Fin D) ↦ normalizedGaussianWishart x i j) := by
    simp only [normalizedGaussianWishart, Matrix.smul_apply]
    exact hTrace.inv.smul (hEntry i j)
  simp only [wishartPermutationTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPow_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun u _ ↦
    Finset.measurable_fun_sum _ fun v _ ↦
      measurable_const.mul (Finset.measurable_fun_prod _ fun j _ ↦ hNorm (v j) (u j)))

private theorem integrable_wishartPermutationTrace_normalized {D b k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Integrable (fun x : Sample (Fin b × Fin D) ↦ wishartPermutationTrace σ (normalizedGaussianWishart x))
      (law (Fin b × Fin D)) := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_wishartPermutationTrace_normalized σ).aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  have hx := normalizedWishartForDimer_psd x
  rw [Real.norm_of_nonneg (wishartPermutationTrace_nonneg σ _ hx)]
  exact (wishartPermutationTrace_le_trace_pow σ _ hx).trans (pow_le_one₀
    (Complex.nonneg_iff.mp hx.trace_nonneg).1 (normalizedWishartForDimer_trace_re_le_one x))

private theorem gaussianCovariance_trace_re_ae_pos {b D : ℕ} (hb : 0 < b) (hD : 0 < D) :
    ∀ᵐ x : Sample (Fin b × Fin D) ∂law (Fin b × Fin D), 0 < (gaussianProbeMatrix x).trace.re := by
  let i : Fin D := ⟨0, hD⟩
  have hP := (measurePreserving_eval (fun _ : Fin D ↦ law (Fin b)) i).comp
    (gaussianArrayColumns_measurePreserving b)
  have hX := hP.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos hb)
  filter_upwards [hX] with x hx
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  · exact div_pos hx (by exact_mod_cast hb)

private theorem gaussianCovariance_trace_raw_eq_norm_sq {b D : ℕ} (hb : 0 < b) (hD : 0 < D)
    (x : Sample (Fin b × Fin D)) : (gaussianProbeMatrix x).trace.re = ‖x‖ ^ 2 / (2 * b) := by
  have h := gaussianWishartRadial_eq_norm_sq x
  simp only [gaussianWishartRadial, Fintype.card_fin] at h
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_eq_div_iff hD' (by positivity : (2 : ℝ) * b * D ≠ 0)] at h
  apply (eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)).mpr
  exact mul_right_cancel₀ hD' (by simpa only [mul_assoc] using h)

private theorem gaussianCovariance_trace_nat_integral {b D : ℕ} (hb : 0 < b) (hD : 0 < D) (k : ℕ) :
    Integrable (fun x : Sample (Fin b × Fin D) ↦ (gaussianProbeMatrix x).trace.re ^ k) (law (Fin b × Fin D)) ∧
      (∫ x : Sample (Fin b × Fin D), (gaussianProbeMatrix x).trace.re ^ k ∂law (Fin b × Fin D)) =
        ((b * D).ascFactorial k : ℝ) / (b : ℝ) ^ k := by
  let W (x : Sample (Fin b × Fin D)) := gaussianWishartRadial x ^ k
  let m : ℕ := b * D
  have hm : 0 < m := Nat.mul_pos hb hD
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := gaussianWishartRadial_rpow_lintegral (I := Fin D) (p := b) (s := (k : ℝ))
    (by simpa only [Fintype.card_fin] using hm) (by simp only [Fintype.card_fin]; exact add_pos_of_pos_of_nonneg hmR (Nat.cast_nonneg _))
  simp only [Fintype.card_fin, Real.rpow_natCast] at hL
  rw [Real.rpow_neg hmR.le, Real.rpow_natCast] at hL
  have hG := wishartGammaRatio_eq_ascFactorial hm k
  unfold wishartGammaRatio at hG
  rw [hG, inv_mul_eq_div] at hL
  have hMeas : Measurable W := by
    unfold W
    simp_rw [gaussianWishartRadial_eq_norm_sq]
    fun_prop
  have hW₀ (x : Sample (Fin b × Fin D)) : 0 ≤ W x := by
    unfold W
    rw [gaussianWishartRadial_eq_norm_sq]
    positivity
  have hWint : Integrable W (law (Fin b × Fin D)) := by
    refine ⟨hMeas.aestronglyMeasurable, ?_⟩
    simp_rw [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal (hW₀ _)]
    rw [show (∫⁻ x, ENNReal.ofReal (W x) ∂law (Fin b × Fin D)) = _ from hL]
    exact ENNReal.ofReal_lt_top
  have hEq (x : Sample (Fin b × Fin D)) : (gaussianProbeMatrix x).trace.re ^ k =
      (D : ℝ) ^ k * W x := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    unfold W
    rw [gaussianWishartRadial, Fintype.card_fin, div_pow, mul_div_cancel₀ _ (pow_ne_zero k hD')]
  simp_rw [hEq]
  refine ⟨hWint.const_mul _, ?_⟩
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW₀) hMeas.aestronglyMeasurable]
  have hL' : (∫⁻ x, ENNReal.ofReal (W x) ∂law (Fin b × Fin D)) =
      ENNReal.ofReal (((b * D).ascFactorial k : ℝ) / ((b * D : ℕ) : ℝ) ^ k) := hL
  rw [hL', ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rw [mul_pow]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp [pow_ne_zero k hD']

/-- Exact expectation of every mixed trace moment of the native
trace-normalized internal Wishart matrix. The denominator is the
recipient-independent Gaussian radial moment. -/
theorem wishartPermutationTrace_integral {D b k : ℕ} (hb : 0 < b) (hD : 0 < D)
    (σ : Equiv.Perm (Fin k)) :
    (∫ x : Sample (Fin b × Fin D), wishartPermutationTrace σ (normalizedGaussianWishart x)
      ∂law (Fin b × Fin D)) =
      (permOp (copyPerm (Fin D) k) σ * groupAlgebraRep (copyPerm (Fin D) k) (fixSum b k)).trace.re /
        ((b * D).ascFactorial k : ℝ) := by
  let _ : Nonempty (Fin b × Fin D) :=
    ⟨(⟨0, hb⟩, ⟨0, hD⟩)⟩
  let A (x : Sample (Fin b × Fin D)) := wishartPermutationTrace σ (normalizedGaussianWishart x)
  let R (r : ℝ) := (r ^ 2 / (2 * b)) ^ k
  let C : ℝ := ((b * D).ascFactorial k : ℕ)
  have hC : 0 < C := by
    have hm : 0 < b * D := Nat.mul_pos hb hD
    have h := Nat.ascFactorial_pos (b * D - 1) k
    rw [show b * D - 1 + 1 = b * D by omega] at h
    unfold C
    exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hR : Measurable R := by unfold R; fun_prop
  have hR₀ (r : ℝ) : 0 ≤ R r := by unfold R; positivity
  have hR_eq (x : Sample (Fin b × Fin D)) : R ‖x‖ = (gaussianProbeMatrix x).trace.re ^ k := by
    rw [gaussianCovariance_trace_raw_eq_norm_sq hb hD]
  have hRM := gaussianCovariance_trace_nat_integral hb hD k
  have hRi : Integrable (fun x ↦ R ‖x‖) (law (Fin b × Fin D)) := by simpa only [hR_eq] using hRM.1
  have hA : Measurable A := measurable_wishartPermutationTrace_normalized σ
  have hAi : Integrable A (law (Fin b × Fin D)) := integrable_wishartPermutationTrace_normalized σ
  have hA₀ (x : Sample (Fin b × Fin D)) : 0 ≤ A x :=
    wishartPermutationTrace_nonneg σ _ (normalizedWishartForDimer_psd x)
  have hScale (r : ℝ) (hr : 0 < r) (x : Sample (Fin b × Fin D)) : A (r • x) = A x := by
    unfold A
    rw [normalizedGaussianWishart_real_smul hr.ne']
  have h := (gaussian_radial_mul_angular_real_integral_of_nonneg hR hR₀ hRi hA hA₀ hAi hScale).2
  have hRaw : (fun x : Sample (Fin b × Fin D) ↦ R ‖x‖ * A x) =ᵐ[law (Fin b × Fin D)]
      fun x ↦ wishartPermutationTrace σ (gaussianProbeMatrix x) := by
    filter_upwards [gaussianCovariance_trace_re_ae_pos hb hD] with x hx
    have hS : (gaussianProbeMatrix x).trace.re • normalizedGaussianWishart x = gaussianProbeMatrix x := by
      rw [normalizedGaussianWishart, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    rw [hR_eq]
    change (gaussianProbeMatrix x).trace.re ^ k * wishartPermutationTrace σ (normalizedGaussianWishart x) =
      wishartPermutationTrace σ (gaussianProbeMatrix x)
    rw [← wishartPermutationTrace_real_smul, hS]
  rw [integral_congr_ae hRaw, (wishartPermutationTrace_raw_integral σ).2] at h
  simp_rw [hR_eq] at h
  rw [hRM.2, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h
  change _ = C / (b : ℝ) ^ k * (∫ x, A x ∂law (Fin b × Fin D)) at h
  change (∫ x, A x ∂law (Fin b × Fin D)) = _ / C
  have hbₖ : (b : ℝ) ^ k ≠ 0 := pow_ne_zero k hb'.ne'
  rw [inv_pow] at h
  field_simp [hbₖ, hC.ne'] at h ⊢
  linarith

private theorem fixSum_block_scalar (b k : ℕ) (l : IrrepLabel (Equiv.Perm (Fin k))) :
    IrrepLabel.block l (fixSum b k) = fixScalar b l • 1 := by
  have hs : IrrepLabel.centralIdem l * fixSum b k = fixScalar b l • IrrepLabel.centralIdem l := by
    rw [fixSum_eq_sum, Finset.mul_sum, Finset.sum_eq_single l]
    · rw [mul_smul_comm, IrrepLabel.centralIdem_mul_self]
    · intro μ _ hμ
      rw [mul_smul_comm, IrrepLabel.centralIdem_mul_centralIdem_of_ne (Ne.symm hμ), smul_zero]
    · simp
  have h := congrArg (IrrepLabel.block l) hs
  rw [IrrepLabel.block_centralIdem_mul, ite_eq_left rfl] at h
  simpa only [IrrepLabel.block, map_smul, Pi.smul_apply, IrrepLabel.wedderburnEquiv_centralIdem,
    Pi.single_eq_same] using h

/-- The trace of an individual replica permutation in the internal
covariance moment, decomposed on QICLean's Schur--Weyl sectors. -/
theorem wishartPermutationTrace_sector_sum {D b k : ℕ} (hb : 0 < b) (hD : 0 < D)
    (σ : Equiv.Perm (Fin k)) :
    (∫ x : Sample (Fin b × Fin D), wishartPermutationTrace σ (normalizedGaussianWishart x)
      ∂law (Fin b × Fin D)) =
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)), fixScalar b l *
        (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
        multiplicity (copyPerm (Fin D) k) l).re / ((b * D).ascFactorial k : ℝ) := by
  rw [wishartPermutationTrace_integral hb hD σ]
  have h := TensorPower.trace_mul_tensorPow_eq_sum (q := D) (MonoidAlgebra.single σ 1 * fixSum b k) 1
  rw [show Matrix.diagonal (1 : Fin D → ℂ) = 1 from Matrix.diagonal_one,
    tensorPow_one, Matrix.mul_one, map_mul, groupAlgebraRep_single, one_smul] at h
  simp only [glChar_one] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [IrrepLabel.block_mul, fixSum_block_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

open scoped Classical in
/-- An exact dimension-`D` alternant identity for the symmetric-group
character values needed by the internal Gaussian trace moments.
It uses QICLean's Weyl character formula directly. -/
theorem wishartPermutation_character_alternant {D k : ℕ} (σ : Equiv.Perm (Fin k)) (y : Fin D → ℂ) :
    Partition.alternant (Partition.shiftedPart (0 : Fin D → ℕ)) y *
      (∑ f : Fin k → Fin D, if copyPerm (Fin D) k σ f = f then ∏ j, y (f j) else 0) =
      ∑ l : IrrepLabel (Equiv.Perm (Fin k)), if HasRows D l then
        (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace *
          Partition.alternant (Partition.shiftedPart (part D l)) y else 0 := by
  classical
  let Δ := Partition.alternant (Partition.shiftedPart (0 : Fin D → ℕ)) y
  let χ (l : IrrepLabel (Equiv.Perm (Fin k))) :=
    (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace
  have hTrace := trace_mul_tensorPow_eq_sum (MonoidAlgebra.single σ 1) y
  rw [groupAlgebraRep_single, one_smul] at hTrace
  have hDiag :
      (permOp (copyPerm (Fin D) k) σ * tensorPow (Matrix.diagonal y)).trace =
        ∑ f : Fin k → Fin D, if copyPerm (Fin D) k σ f = f then ∏ j, y (f j) else 0 := by
    rw [tensorPow_diagonal, Matrix.trace]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, permOp_apply_apply]
    split_ifs <;> simp
  rw [← hDiag, hTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : HasRows D l
  · rw [ite_eq_left hl]
    change Δ * (χ l * glChar D l y) = _
    rw [mul_left_comm Δ, show Δ * glChar D l y = _ from alternant_mul_glChar hl y]
  · rw [ite_eq_right hl, glChar_eq_zero_of_not_hasRows hl, mul_zero, mul_zero]

/-- Multiplying an alternant by a power sum raises a single exponent
by the length of the corresponding permutation cycle. Repeated
exponents already vanish under QICLean's alternant identity. -/
theorem wishartAlternant_mul_powerSum {D : ℕ} {R : Type*} [CommRing R]
    (α : Fin D → ℕ) (r : ℕ) (y : Fin D → R) :
    Partition.alternant α y * (∑ j, y j ^ r) =
      ∑ j : Fin D, Partition.alternant (fun i ↦ α i + if i = j then r else 0) y := by
  classical
  simp only [Partition.alternant_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D))) (t := (Finset.univ : Finset (Equiv.Perm (Fin D))))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun j ↦ y j ^ r), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hProd : (∏ i : Fin D, y (σ i) ^ (if i = j then r else 0)) = y (σ j) ^ r := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  simp_rw [pow_add, Finset.prod_mul_distrib, hProd, mul_assoc]

/-- Sorting the exponents in the cycle update contributes exactly the
sign of the sorting permutation. -/
theorem wishartAlternant_permute_exponents {D : ℕ} {R : Type*} [CommRing R]
    (α : Fin D → ℕ) (y : Fin D → R) (σ : Equiv.Perm (Fin D)) :
    Partition.alternant (α ∘ σ) y = (Equiv.Perm.sign σ : R) * Partition.alternant α y := by
  have h : (Matrix.of fun i j => y i ^ (α ∘ σ) j) =
      (Matrix.of fun i j => y i ^ α j).submatrix id σ := rfl
  rw [Partition.alternant, h, Matrix.det_permute', Partition.alternant]

open scoped Kronecker

private theorem traceNormalized_kronecker_left_trace_one {K L : Type*} [Fintype K] [Fintype L]
    {A : Matrix K K ℂ} (hA : A.trace = 1) (B : Matrix L L ℂ) :
    traceNormalized (A ⊗ₖ B) = A ⊗ₖ traceNormalized B := by
  unfold traceNormalized
  rw [Matrix.trace_kronecker, hA, one_mul, Matrix.kronecker_smul]

/-- Compress one actual native donor leg of a dimer while preserving the
entire internal covariance. The white Gaussian sample can be held fixed
before applying this identity. -/
theorem native_dimer_singleGift_conditional_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ)
    (τ : Matrix (Fin D) (Fin D) ℂ) (hτ : τ.PosSemidef) (hTrace : τ.trace = 1)
    (y : Sample (Fin 2 × Fin D)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace (τ ⊗ₖ donorDensity y) x) ∂law (Fin a × (Fin D × Fin D))) =
      ∫⁻ x, f (gaussianProbeTrace (τ ⊗ₖ normalizedGaussianWishart (oppositeDonorSample D y)) x)
        ∂law (Fin a × (Fin D × Fin 2)) := by
  let C := CFC.sqrt τ
  let B := donorMatrix y
  let e : Fin 2 ↪ Fin D := ⟨Fin.castLE hD, fun i j h ↦ Fin.ext (congrArg (fun z : Fin D ↦ z.val) h)⟩
  have hC : Cᴴ = C := (CFC.sqrt_nonneg τ).posSemidef.isHermitian.eq
  have hCC : C * C = τ := by simpa only [C, pow_two] using CFC.sq_sqrt τ hτ.nonneg
  have h := compress_donor_probe_lintegral a ((Function.Embedding.refl (Fin D)).prodMap e)
    (C ⊗ₖ B) f hf
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hC, hCC,
    traceNormalized_kronecker_left_trace_one hTrace] at h
  rw [donor_opposite_gram_eq_wishart (by omega : 0 < D)] at h
  exact h

#print axioms gaussian_radial_mul_angular_real_integral_of_nonneg

#print axioms wishartPermutationTrace_integral
#print axioms wishartPermutationTrace_sector_sum
#print axioms wishartPermutation_character_alternant
#print axioms wishartAlternant_mul_powerSum
#print axioms wishartAlternant_permute_exponents
#print axioms native_dimer_singleGift_conditional_lintegral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
