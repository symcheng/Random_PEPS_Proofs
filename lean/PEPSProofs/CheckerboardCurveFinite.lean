import PEPSProofs.BiasConstantMoments
import PEPSProofs.CheckerboardWardSlice
import PEPSProofs.ReadoutCavityMoment

/-! Integrability of the row Hessian for more than four rows.
Only the trace-one input needs to be positive. No bound or
tracelessness assumption on the test matrix is needed here. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {k : ℕ}

theorem cbCurve_probe (S : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    (deletionRowOutput S g).trace.re = gaussianProbeTrace Sᵀ g := by
  let G := deletionGaussianRows g
  have he : gaussianProbeMatrix g = (k : ℝ)⁻¹ • (Gᴴ * G)ᵀ := by
    ext i j
    simp only [G, gaussianProbeMatrix_apply, gaussianSiteEntry, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, deletionGaussianRows,
      Complex.star_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp only [mul_comm]
  rw [gaussianProbeTrace, he, Matrix.mul_smul, Matrix.trace_smul, ← Matrix.transpose_mul,
    Matrix.trace_transpose, deletionRowOutput, Matrix.trace_smul, Matrix.trace_mul_cycle]

theorem cbCurve_output_moments (S : Matrix I I ℂ) (i j : Fin k) :
    AllMoments (law (Fin k × I)) (fun g ↦ deletionRowOutput S g i j) := by
  simp only [deletionRowOutput, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    deletionGaussianRows, Complex.real_smul, Complex.star_def]
  have hm (i : Fin k) (a : I) : AllMoments (law (Fin k × I)) (coordinate (i,a)) :=
    memLp_coordinate _
  have hc (a : I) : AllMoments (law (Fin k × I)) (fun g ↦ (starRingEnd ℂ) (coordinate (j,a) g)) :=
    memLp_conj_coordinate _
  refine AllMoments.mul (fun _ _ ↦ memLp_const _) (AllMoments.sum _ fun a _ ↦ ?_)
  exact AllMoments.mul (AllMoments.sum _ fun b _ ↦
    (hm i b).mul (fun _ _ ↦ memLp_const _)) (hc a)

theorem cbCurve_square_moments (S D : Matrix I I ℂ) :
    AllMoments (law (Fin k × I)) (fun g ↦
      ‖(deletionRowOutput S g).trace • deletionRowOutput D g -
        (deletionRowOutput D g).trace • deletionRowOutput S g‖ ^ 2) := by
  have ht (M : Matrix I I ℂ) :
      AllMoments (law (Fin k × I)) (fun g ↦ (deletionRowOutput M g).trace) :=
    AllMoments.sum _ fun i _ ↦ cbCurve_output_moments M i i
  simp only [Matrix.frobenius_norm_sq_eq_sum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine AllMoments.sum _ fun i _ ↦ AllMoments.sum _ fun j _ ↦ ?_
  have hu := (ht S).mul (cbCurve_output_moments D i j)
  have hv := (ht D).mul (cbCurve_output_moments S i j)
  simp only [sq]
  exact AllMoments.mul (fun p hp ↦ ((hu p hp).sub (hv p hp)).norm)
    (fun p hp ↦ ((hu p hp).sub (hv p hp)).norm)

theorem cbCurve_ratio_le {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    u / x ^ 3 ≤ u ^ 4 + (x ^ 4)⁻¹ := by
  have hi := inv_nonneg.mpr hx
  rw [div_eq_mul_inv, ← inv_pow, ← inv_pow]
  rcases le_total u x⁻¹ with h | h
  · calc
      _ ≤ x⁻¹ * x⁻¹ ^ 3 := mul_le_mul_of_nonneg_right h (pow_nonneg hi _)
      _ = x⁻¹ ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · calc
      _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi h 3) hu
      _ = u ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem cbCurve_ratio_integrable [DecidableEq I] (hk : 4 < k) {S : Matrix I I ℂ}
    (hS : S.PosSemidef) (hs : S.trace = 1) {u : Sample (Fin k × I) → ℝ}
    (hu : AllMoments (law (Fin k × I)) u) (hn : ∀ g, 0 ≤ u g) :
    Integrable (fun g ↦ u g / (deletionRowOutput S g).trace.re ^ 3) (law (Fin k × I)) := by
  have hp : Sᵀ.trace = 1 := (Matrix.trace_transpose _).trans hs
  have hi := (gaussianProbeTrace_inverse_fourth hk Sᵀ hS.transpose hp).1
  have h₄ : Integrable (fun g ↦ u g ^ 4) (law (Fin k × I)) := by
    simp_rw [show ∀ t : ℝ, t ^ 4 = t * t * (t * t) by intros; ring]
    exact memLp_one_iff_integrable.mp (((hu.mul hu).mul (hu.mul hu)) 1 (by simp))
  simp_rw [cbCurve_probe]
  have hm := (hu 1 (by simp)).aestronglyMeasurable.aemeasurable
  refine (h₄.add hi).mono' ((hm.div
    ((measurable_gaussianProbeTrace _).pow_const 3).aemeasurable).aestronglyMeasurable) ?_
  refine ae_of_all _ fun g ↦ ?_
  have hx : 0 ≤ gaussianProbeTrace Sᵀ g := by
    rw [← cbCurve_probe]
    have h : (deletionRowOutput S g).PosSemidef :=
      (hS.mul_mul_conjTranspose_same (deletionGaussianRows g)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (Complex.nonneg_iff.mp h.trace_nonneg).1
  rw [Real.norm_of_nonneg (div_nonneg (hn g) (pow_nonneg hx _))]
  exact cbCurve_ratio_le (hn g) hx

end PEPSProofs.ReadoutBorn
