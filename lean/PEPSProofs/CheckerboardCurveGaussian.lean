import PEPSProofs.CheckerboardCurveContractions
import PEPSProofs.CheckerboardCurveTransport

/-! Evaluate each term of the signed expansion in the eigenbasis of S.
All rotations and rescalings use the same Gaussian sample for S and D. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

def cbCurveDiag (v : I → ℝ) := Matrix.diagonal (fun i ↦ (v i : ℂ))

theorem cbCurve_eigenbasis {S : Matrix I I ℂ} (hS : S.PosSemidef) :
    ∃ E : unitaryGroup I ℂ, cbWardConjugate E S = cbCurveDiag hS.isHermitian.eigenvalues := by
  let U := hS.isHermitian.eigenvectorUnitary
  let E : unitaryGroup I ℂ := ⟨U.val.map star, Matrix.map_star_mem_unitaryGroup_iff.mpr U.property⟩
  refine ⟨E, ?_⟩
  have he : E.valᵀ = U.valᴴ := rfl
  have he' : (E.valᴴ)ᵀ = U.val := by
    ext i j
    simp [E]
  rw [cbWardConjugate, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    he, he', ← Matrix.mul_assoc]
  have h := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h

theorem cbCurve_rows_rotate (E : unitaryGroup I ℂ) (S D : Matrix I I ℂ) :
    (∫ g, cbCurveRows S D g ∂law (Fin k × I)) =
      ∫ g, cbCurveRows (cbWardConjugate E S) (cbWardConjugate E D) g ∂law (Fin k × I) := by
  have h := gaussianRotateRows_measurePreserving k E
  have he := integral_map h.measurable.aemeasurable
    ((measurable_cbCurveRows (k := k) (cbWardConjugate E S) (cbWardConjugate E D)).aestronglyMeasurable
      (μ := Measure.map _ (law (Fin k × I))))
  rw [h.map_eq] at he
  rw [he]
  simp only [cbCurveRows, cbWardConjugate, checkerboardSignedRowOutput_rotate]

theorem cbCurve_read_diagonal (v : I → ℝ) (g : Sample (Fin k × I)) :
    cbCurveRead (cbCurveDiag v) g = checkerboardGaussianRayReadout (cbCurveRepeat k v) g := by
  rw [cbCurveRead, cbCurve_probe, cbCurveDiag, Matrix.diagonal_transpose]
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Complex.re_ofReal_mul, Complex.re_sum, gaussianProbeMatrix_apply, gaussianSiteEntry,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [checkerboardGaussianRayReadout, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold cbCurveRepeat
  ring

def cbCurveTilted (k : ℕ) (v : I → ℝ) (t : ℝ) (A : Matrix I I ℂ) :=
  checkerboardWhitenedInput (checkerboardRayCovariance v (t / k)) A

open scoped NNReal in
theorem cbCurve_gaussian_term {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t)
    (A B : Matrix I I ℂ) (F : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ → ℝ)
    (hf : Measurable (fun g ↦ F (deletionRowOutput A g) (deletionRowOutput B g))) (n : ℕ) :
    cbCurveLaplace (law (Fin k × I)) (cbCurveRead (cbCurveDiag v))
      (fun g ↦ F (deletionRowOutput A g) (deletionRowOutput B g)) n t =
      t ^ n * (checkerboardGaussianRayNormalizer (cbCurveRepeat k v) t *
        ∫ g, F (deletionRowOutput (cbCurveTilted k v t A) g)
          (deletionRowOutput (cbCurveTilted k v t B) g) ∂law (Fin k × I)) := by
  have he (q : Fin k × I) : 0 ≤ cbCurveRepeat k v q :=
    div_nonneg (hv _) (Nat.cast_nonneg _)
  have h := checkerboardGraphSpectral_tilt_reindex (MeasurePreserving.id (law (Fin k × I)))
    _ he (cbCurve_read_diagonal v) ht _ hf
  let u (i : I) : ℝ≥0 := ⟨t * (v i / k), mul_nonneg ht (div_nonneg (hv i) (Nat.cast_nonneg _))⟩
  have hc : (fun i ↦ (1 + (u i : ℝ))⁻¹) = checkerboardRayCovariance v (t / k) := by
    ext i
    change (1 + t * (v i / k))⁻¹ = (1 + t / k * v i)⁻¹
    ring_nf
  unfold cbCurveLaplace
  simp_rw [mul_comm (cbCurveRead _ _) t]
  refine congrArg (t ^ n * ·) (h.trans ?_)
  refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
  let g' := deletionGaussianScale (fun q : Fin k × I ↦ u q.2) g
  change F (deletionRowOutput A g') (deletionRowOutput B g') = _
  unfold g'
  rw [checkerboardSignedRowOutput_scale u, checkerboardSignedRowOutput_scale u, hc]
  rfl

variable [NeZero k]

omit [DecidableEq I] in
theorem measurable_cbCurvePair (A B : Matrix I I ℂ) :
    Measurable (fun g : Sample (Fin k × I) ↦
      cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g)) := by
  have he (C : Matrix I I ℂ) (i j : Fin k) :
      Measurable (fun g ↦ Matrix.tracelessPart (deletionRowOutput C g) i j) := by
    have hm := measurable_cbCurveOutput (k := k) C
    simp only [Matrix.tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hm.eval_matrix (i := i) (j := j)).sub
      (((measurable_cbTrace hm).const_mul _).mul_const _)
  simp only [cbCurvePair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (he A i j).mul (he B j i)

theorem cbCurve_real_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : AllMoments μ f) : (∫ g, (f g).re ∂μ) = (∫ g, f g ∂μ).re := by
  exact integral_re (memLp_one_iff_integrable.mp (hf 1 (by simp)))

theorem cbCurve_gaussian_moments {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t)
    (D : Matrix I I ℂ) :
    let A := cbCurveTilted k v t (cbCurveDiag v)
    let B := cbCurveTilted k v t D
    cbCurveExpanded k (cbCurveDiag v) D t =
      checkerboardGaussianRayNormalizer (cbCurveRepeat k v) t *
        ((cbCurveTwo k B B).re - 2 * t * (cbCurveThree k B B A).re +
          t ^ 2 / 2 * (cbCurveFour k B B A A).re) := by
  intro A B
  let S := cbCurveDiag v
  have hm := measurable_cbTrace (measurable_cbCurveOutput (k := k) D)
  have h₂ := cbCurve_gaussian_term (k := k) hv ht S D (fun _ Y ↦ (cbCurvePair Y Y).re)
    (Complex.continuous_re.measurable.comp (measurable_cbCurvePair D D)) 0
  have h₃ := cbCurve_gaussian_term hv ht S D (fun X Y ↦ (Y.trace * cbCurvePair Y X).re)
    (Complex.continuous_re.measurable.comp (hm.mul (measurable_cbCurvePair D S))) 1
  have h₄ := cbCurve_gaussian_term hv ht S D (fun X Y ↦ (Y.trace ^ 2 * cbCurvePair X X).re)
    (Complex.continuous_re.measurable.comp ((hm.pow_const 2).mul (measurable_cbCurvePair S S))) 2
  have hb := cbCurve_trace_moments (k := k) B
  rw [cbCurve_real_moment (cbCurve_pair_moments (k := k) B B)] at h₂
  rw [cbCurve_real_moment (hb.mul (cbCurve_pair_moments B A))] at h₃
  simp only [sq] at h₄
  rw [cbCurve_real_moment ((hb.mul hb).mul (cbCurve_pair_moments A A))] at h₄
  unfold cbCurveExpanded cbCurveWickTwo cbCurveWickThree cbCurveWickFour
  simp only [cbCurveTwo, cbCurveThree, cbCurveFour, A, B, S, sq] at *
  rw [h₂, h₃, h₄]
  ring

/- The first argument is the dimensionless matrix (t/k) A. -/
def cbCurvePoly (k : ℕ) (P B : Matrix I I ℂ) : ℂ :=
  (B * B).trace * (1 + k / 2 * (P * P).trace) - 4 * (B * B * P).trace +
    2 * (B * B * P * P).trace + (B * P * B * P).trace -
    2 * k * B.trace * ((B * P).trace - (B * P * P).trace) +
    (k : ℂ) ^ 2 / 2 * B.trace ^ 2 * (P * P).trace

theorem cbCurve_poly (A B : Matrix I I ℂ) (t : ℝ) :
    (cbCurveTwo k B B).re - 2 * t * (cbCurveThree k B B A).re +
      t ^ 2 / 2 * (cbCurveFour k B B A A).re =
      (1 - 1 / (k : ℝ) ^ 2) * (cbCurvePoly k (((t : ℂ) / k) • A) B).re := by
  rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul,
    ← Complex.sub_re, ← Complex.add_re]
  congr 1
  rw [cbCurve_two_eval, cbCurve_three_cross, cbCurve_four_eval]
  simp only [cbCurvePoly, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  push_cast
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

def cbCurveX (k : ℕ) (v : I → ℝ) (t : ℝ) (i : I) := t / k * cbCurveWeight v (t / k) i

omit [Fintype I] [DecidableEq I] in
theorem cbCurve_x_cov {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    checkerboardRayCovariance v (t / k) i = 1 - cbCurveX k v t i ∧
    cbCurveX k v t i ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := cbCurve_covariance hv (show 0 ≤ t / k by positivity) i
  have h : checkerboardRayCovariance v (t / k) i = 1 - cbCurveX k v t i := by
    unfold checkerboardRayCovariance cbCurveX cbCurveWeight
    have := hv i
    have hk := NeZero.pos k
    field_simp
    ring
  rw [h] at hc
  exact ⟨h, by constructor <;> linarith [hc.1, hc.2.1]⟩

omit [NeZero k] in
theorem cbCurve_tilt_diag {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) / k) • cbCurveTilted k v t (cbCurveDiag v) = cbCurveDiag (cbCurveX k v t) := by
  ext i j
  by_cases h : i = j
  · subst j
    have hc := (cbCurve_covariance hv (show 0 ≤ t / k by positivity) i).1.le
    simp only [cbCurveTilted, checkerboardWhitenedInput, cbCurveDiag,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq]
    rw [mul_right_comm _ (v i : ℂ), ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hc]
    unfold checkerboardRayCovariance cbCurveX cbCurveWeight
    push_cast
    ring
  · simp [cbCurveTilted, checkerboardWhitenedInput, cbCurveDiag, h]

def cbCurveRowDensity (k : ℕ) (v : I → ℝ) (D : Matrix I I ℂ) (t : ℝ) :=
  (1 - 1 / (k : ℝ) ^ 2) * checkerboardGaussianRayNormalizer (cbCurveRepeat k v) t *
    (cbCurvePoly k (cbCurveDiag (cbCurveX k v t)) (cbCurveTilted k v t D)).re

theorem cbCurve_gaussian_eval {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t)
    (D : Matrix I I ℂ) :
    cbCurveExpanded k (cbCurveDiag v) D t = cbCurveRowDensity k v D t := by
  rw [cbCurve_gaussian_moments hv ht, cbCurve_poly, cbCurve_tilt_diag hv ht,
    cbCurveRowDensity]
  ring

theorem cbCurve_row_density_integral (hk : 4 < k) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hS : (cbCurveDiag v).PosSemidef) (hs : (cbCurveDiag v).trace = 1)
    {D : Matrix I I ℂ} (hD : D.IsHermitian) :
    IntegrableOn (cbCurveRowDensity k v D) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, cbCurveRowDensity k v D t) =
        ∫ g, cbCurveRows (cbCurveDiag v) D g ∂law (Fin k × I) := by
  obtain ⟨hi, he⟩ := cbCurve_expanded hk hS hs hD
  have ha : cbCurveExpanded k (cbCurveDiag v) D =ᵐ[volume.restrict (Set.Ioi 0)]
      cbCurveRowDensity k v D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cbCurve_gaussian_eval hv (Set.mem_Ioi.mp ht).le D
  exact ⟨hi.congr ha, (integral_congr_ae ha.symm).trans he⟩

end PEPSProofs.ReadoutBorn
