import PEPSProofs.BornTiltGammaStep
import PEPSProofs.GaussianDeletionFrobeniusMoment
import PEPSProofs.FrontierHaarBoundary

/-! Positive and inverse powers of probes of the same Gaussian sample.
Repeated use of the first-order Laplace identity keeps the joint
tilt, including when the positive and inverse readouts are different. -/

open MeasureTheory QICLean.ComplexGaussian Matrix Set
open scoped BigOperators ComplexOrder ENNReal NNReal Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.ReadoutBorn.MixedProbe

/-- Exponential tilts add their parameters, so each reciprocal factor
can be integrated out with the same upper bound. -/
theorem inverse_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (z : Ω → ℝ) (F : Ω → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hz : Measurable z) (hF : Measurable F) (hPos : ∀ᵐ ω ∂μ, 0 < z ω)
    (hTilt : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ) ≤
        C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) * ENNReal.ofReal ((z ω)⁻¹) ^ n ∂μ) ≤
      C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t * z ω))) * ENNReal.ofReal ((z ω)⁻¹) ^ n ∂μ := by
  induction n generalizing t with
  | zero => simpa using hTilt t ht
  | succ n ih =>
    let E (s : ℝ) (ω : Ω) := ENNReal.ofReal (Real.exp (-(s * z ω)))
    let w (ω : Ω) := ENNReal.ofReal ((z ω)⁻¹)
    have hm (s : ℝ) : Measurable (E s) := by unfold E; fun_prop
    have hw : Measurable w := by unfold w; fun_prop
    have add (s : ℝ) (ω : Ω) : E (t + s) ω = E t ω * E s ω := by
      unfold E
      rw [add_mul, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simp only [pow_succ _ n, ← mul_assoc]
    rw [deletion_weighted_inverse_first_laplace μ z (fun ω ↦ F ω * E t ω * w ω ^ n)
        hz ((hF.mul (hm t)).mul (hw.pow_const n)) hPos,
      deletion_weighted_inverse_first_laplace μ z (fun ω ↦ E t ω * w ω ^ n)
        hz ((hm t).mul (hw.pow_const n)) hPos, ← lintegral_const_mul' C _ hC]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := ih (t + s) (add_nonneg ht (mem_Ioi.mp hs).le)
    change (∫⁻ ω, F ω * E (t + s) ω * w ω ^ n ∂μ) ≤ C * ∫⁻ ω, E (t + s) ω * w ω ^ n ∂μ at h
    simp only [add, ← mul_assoc, mul_right_comm _ (E s _)] at h
    exact h

theorem inverse_even {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (z : Ω → ℝ) (F : Ω → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hz : Measurable z) (hF : Measurable F) (hPos : ∀ᵐ ω ∂μ, 0 < z ω)
    (hTilt : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ) ≤
        C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t * z ω))) ∂μ)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (-(t * z ω))) * ENNReal.ofReal ((z ω ^ 2)⁻¹) ^ n ∂μ) ≤
      C * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t * z ω))) * ENNReal.ofReal ((z ω ^ 2)⁻¹) ^ n ∂μ := by
  have h := inverse_nat μ z F hC hz hF hPos hTilt (2 * n) t ht
  have he : ∀ᵐ ω ∂μ, ENNReal.ofReal ((z ω ^ 2)⁻¹) ^ n = ENNReal.ofReal ((z ω)⁻¹) ^ (2 * n) := by
    filter_upwards [hPos] with ω hω
    rw [← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr hω.le), pow_mul]
  exact (lintegral_congr_ae (he.mono fun ω e ↦ congrArg (_ * ·) e)).le.trans
    (h.trans_eq (congrArg (C * ·) (lintegral_congr_ae (he.mono fun ω e ↦ congrArg (_ * ·) e.symm))))

variable {I : Type*} [Fintype I]

private theorem mean_le {B : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (u : I → ℝ≥0) :
    Complex.normSq (∑ j, (↑((1 + (u j : ℝ))⁻¹) : ℂ) * B j j) ≤ 1 := by
  let v (j : I) := (1 + (u j : ℝ))⁻¹
  have hdiag (j : I) : ((B j j).re : ℂ) = B j j := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im, (Complex.nonneg_iff.mp (hB.diag_nonneg (i := j))).2]
  have hreal : (∑ j, (↑(v j) : ℂ) * B j j) = (↑(∑ j, v j * (B j j).re) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, hdiag]
  have h0 (j : I) := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := j))).1
  have hp : 0 ≤ ∑ j, v j * (B j j).re :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by unfold v; positivity) (h0 j)
  have hu : (∑ j, v j * (B j j).re) ≤ 1 := by
    have h := congrArg Complex.re hb
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] at h
    exact le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (h0 j)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))) (le_of_eq h)
  change Complex.normSq (∑ j, (↑(v j) : ℂ) * B j j) ≤ 1
  rw [hreal, Complex.normSq_ofReal]
  exact (mul_le_of_le_one_left hp hu).trans hu

variable [DecidableEq I] {R : Type*} [Fintype R] [DecidableEq R]

/-- A diagonal Gaussian tilt contracts both terms in the second moment
of a positive trace-one probe. -/
theorem tilted {B : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (u : I → ℝ≥0) (hR : 0 < Fintype.card R) :
    (∫ g, deletionComplexTiltWeight (fun j : R × I ↦ u j.2) g *
      Complex.normSq (deletionScalarQuadratic (fun j : I × I ↦ B j.2 j.1) g) ∂law (R × I)) ≤
      1 / (Fintype.card R : ℝ) + 1 := by
  rw [deletion_tilted_scalar_exact _ _ hR]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) (mean_le hB hb u)
  have hsq : (∑ j : I × I, Complex.normSq (B j.2 j.1)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
    rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (hsq.trans_le (FrontierHaar.frobenius_sq_le_one_of_density B hB hb))
  intro j _
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  have hv (i : I) : (1 + (u i : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  exact (mul_le_of_le_one_right (by positivity) (hv j.2)).trans (hv j.1)

/-- The inverse probe is diagonal in this basis. The numerator need not
be diagonal, even within a degenerate eigenspace of the denominator. -/
theorem diagonal {B : Matrix I I ℂ} (hB : B.PosSemidef) (hb : B.trace = 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hR : 0 < Fintype.card R) (n : ℕ) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic (fun j : I × I ↦ B j.2 j.1) g)) *
      ENNReal.ofReal ((deletionTraceReadout w g)⁻¹) ^ n ∂law (R × I)) ≤
      ENNReal.ofReal (1 / (Fintype.card R : ℝ) + 1) *
        ∫⁻ g, ENNReal.ofReal ((deletionTraceReadout w g)⁻¹) ^ n ∂law (R × I) := by
  let k : ℝ := Fintype.card R
  let μ := law (R × I)
  let z := deletionTraceReadout (R := R) w
  let b := fun j : I × I ↦ B j.2 j.1
  let f (g : Sample (R × I)) := Complex.normSq (deletionScalarQuadratic b g)
  have hk : 0 < k := Nat.cast_pos.mpr hR
  have hPos : ∀ᵐ g ∂μ, 0 < z g := deletion_trace_readout_ae_pos w hw hs hR
  have hf0 (g : Sample (R × I)) : 0 ≤ f g := Complex.normSq_nonneg _
  have hCoord (i : R × I) : Measurable (coordinate i : Sample (R × I) → ℂ) := by
    change Measurable (fun g => coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hf : Measurable f := by
    simp only [f, deletionScalarQuadratic, deletionRawQuadratic]
    fun_prop
  have hz : Measurable z := by
    change Measurable (fun g => deletionTraceReadout w g)
    simp only [deletionTraceReadout, norm_coordinate_sq]
    fun_prop
  have hMem : MemLp (fun g => deletionScalarQuadratic b g) 2 μ := by
    simp only [deletionScalarQuadratic, deletionRawQuadratic]
    exact memLp_finsetSum _ fun a _ => (memLp_coordinate_mul_conj a.1 a.2).const_mul _
  have hInt : Integrable f μ := by
    simpa only [f, Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq
  suffices ∀ t : ℝ, 0 ≤ t →
      (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ) ≤
        ENNReal.ofReal (1 / k + 1) * ∫⁻ g, ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ by
    simpa only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one, one_mul] using
      inverse_nat μ z (fun g ↦ ENNReal.ofReal (f g)) ENNReal.ofReal_ne_top hz hf.ennreal_ofReal
        hPos this n 0 le_rfl
  intro t ht
  let u (j : I) : ℝ≥0 := ⟨t / k * w j, mul_nonneg (div_nonneg ht hk.le) (hw j)⟩
  let mass := ∏ j : R × I, (1 + (u j.2 : ℝ))
  let e (g : Sample (R × I)) := Real.exp (-(t * z g))
  have he0 (g : Sample (R × I)) : 0 ≤ e g := Real.exp_nonneg _
  have he1 : ∀ᵐ g ∂μ, e g ≤ 1 := by
    filter_upwards [hPos] with g hg
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hg.le))
  have heMeas : Measurable e := by unfold e; fun_prop
  have heInt : Integrable e μ := by
    refine (integrable_const (1 : ℝ)).mono' heMeas.aestronglyMeasurable ?_
    filter_upwards [he1] with g hg
    simpa only [Real.norm_of_nonneg (he0 g)] using hg
  have hfeInt : Integrable (fun g => f g * e g) μ := by
    refine hInt.mono' (hf.mul heMeas).aestronglyMeasurable ?_
    filter_upwards [he1] with g hg
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 g) (he0 g))]
    exact mul_le_of_le_one_right (hf0 g) hg
  have hWeight (g : Sample (R × I)) :
      deletionComplexTiltWeight (fun j : R × I => u j.2) g = mass * e g := by
    unfold deletionComplexTiltWeight mass e
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    simp only [u, z, neg_mul, Finset.sum_neg_distrib]
    congr 1
    rw [deletionTraceReadout, ← mul_assoc, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    change t / k * w j.2 * ‖coordinate j g‖ ^ 2 = _
    simp only [k, div_eq_mul_inv, mul_assoc]
  have hMass : mass * ∫ g, e g ∂μ = 1 := by
    have h := deletion_complex_gaussian_tilt (fun j : R × I => u j.2) (fun _ => 1) measurable_const
    simpa only [hWeight, mul_one, integral_const_mul, integral_const, probReal_univ, one_smul] using h
  change (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (e g) ∂μ) ≤
    ENNReal.ofReal (1 / k + 1) * ∫⁻ g, ENNReal.ofReal (e g) ∂μ
  simp_rw [← ENNReal.ofReal_mul (hf0 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hfeInt (ae_of_all _ fun g => mul_nonneg (hf0 g) (he0 g)),
    ← ofReal_integral_eq_lintegral_ofReal heInt (ae_of_all _ he0),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / k + 1)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_iff_right₀ (show 0 < mass by unfold mass; positivity)).mp
  rw [mul_left_comm mass (1 / k + 1), hMass, mul_one, ← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (tilted hB hb u hR)
  exact ae_of_all _ fun g => by
    change mass * (f g * e g) = deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g
    rw [hWeight]
    ring

/-- Two arbitrary trace-one positive semidefinite matrices tested on the
same sample. The square costs at most `1 + 1/k` even after reweighting by
the other probe's inverse power `n`. No joint diagonalization is used.
Finiteness of the inverse moment is a separate question. -/
theorem mixed_nat {k : ℕ} (hk : 0 < k) {B T : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1) (hT : T.PosSemidef) (ht : T.trace = 1) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace B x ^ 2) *
      ENNReal.ofReal ((gaussianProbeTrace T x)⁻¹) ^ n ∂law (Fin k × I)) ≤
      ENNReal.ofReal (1 / (k : ℝ) + 1) *
        ∫⁻ x, ENNReal.ofReal ((gaussianProbeTrace T x)⁻¹) ^ n ∂law (Fin k × I) := by
  let U := hT.isHermitian.eigenvectorUnitary
  let V := (U : Matrix I I ℂ)
  let w := hT.isHermitian.eigenvalues
  let B' := Vᴴ * B * V
  let D := Matrix.diagonal fun i => (w i : ℂ)
  have hD : Vᴴ * T * V = D := by
    have h := hT.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hs : ∑ i, w i = 1 := by
    have h : T.trace.re = ∑ i, ((w i : ℂ)).re := by
      rw [← Complex.re_sum]
      exact congrArg Complex.re hT.isHermitian.trace_eq_sum_eigenvalues
    rw [ht, Complex.one_re] at h
    simpa only [Complex.ofReal_re] using h.symm
  have hb' : B'.trace = 1 := by
    unfold B'
    rw [Matrix.trace_mul_cycle, show V * Vᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mul, hb]
  have h := diagonal (R := Fin k) (hB.conjTranspose_mul_mul_same V) hb' w
    hT.eigenvalues_nonneg hs (by simpa using hk) n
  simp only [deletionScalarQuadratic_eq_trace_probe, deletionTraceReadout_eq_probe, Fintype.card_fin] at h
  let W (x : Sample (Fin k × I)) := ENNReal.ofReal ((gaussianProbeTrace D x)⁻¹) ^ n
  let F (x : Sample (Fin k × I)) := ENNReal.ofReal (gaussianProbeTrace B' x ^ 2) * W x
  have h' : (∫⁻ x, F x ∂law (Fin k × I)) ≤
      ENNReal.ofReal (1 / (k : ℝ) + 1) * ∫⁻ x, W x ∂law (Fin k × I) := by
    refine le_trans (lintegral_mono fun x ↦ ?_) h
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [gaussianProbeTrace, sq]
    exact Complex.re_sq_le_normSq _
  have hRot := gaussianRotateRows_measurePreserving k U
  have hmW : Measurable W := by unfold W; fun_prop
  have hmF : Measurable F := by unfold F; fun_prop
  rw [← hRot.lintegral_comp hmF, ← hRot.lintegral_comp hmW] at h'
  simpa only [F, W, ← hD, B', V, gaussianProbeTrace_conjugate] using h'

theorem mixed {k : ℕ} (hk : 0 < k) {B T : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1) (hT : T.PosSemidef) (ht : T.trace = 1) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace B x ^ 2) *
      ENNReal.ofReal ((gaussianProbeTrace T x ^ 2)⁻¹) ^ n ∂law (Fin k × I)) ≤
      ENNReal.ofReal (1 / (k : ℝ) + 1) *
        ∫⁻ x, ENNReal.ofReal ((gaussianProbeTrace T x ^ 2)⁻¹) ^ n ∂law (Fin k × I) := by
  have h := mixed_nat hk hB hb hT ht (2 * n)
  have he : ∀ᵐ x ∂law (Fin k × I), ENNReal.ofReal ((gaussianProbeTrace T x ^ 2)⁻¹) ^ n =
      ENNReal.ofReal ((gaussianProbeTrace T x)⁻¹) ^ (2 * n) := by
    filter_upwards [gaussianProbeTrace_ae_pos_of_pos hk T hT ht] with x hx
    rw [← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr hx.le), pow_mul]
  rw [lintegral_congr_ae he]
  exact (lintegral_congr_ae (he.mono fun x e ↦ congrArg (_ * ·) e)).le.trans h

/-- A finite same-sample bound at every even inverse order below the row
count. In particular three reciprocal squares are allowed for `k > 6`. -/
theorem mixed_gamma {k n : ℕ} (hk : 2 * n < k) {B T : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1) (hT : T.PosSemidef) (ht : T.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace B x ^ 2 *
      gaussianProbeTrace T x ^ (-((2 * n : ℕ) : ℝ))) ∂law (Fin k × I)) ≤
      ENNReal.ofReal (1 / (k : ℝ) + 1) * bornGammaMeanMoment k (-((2 * n : ℕ) : ℝ)) := by
  have h₀ : 0 < k := by omega
  have hpow : 0 < (k : ℝ) + -((2 * n : ℕ) : ℝ) := by
    rw [← sub_eq_add_neg]
    exact sub_pos.mpr (by exact_mod_cast hk)
  have heq : ∀ᵐ x ∂law (Fin k × I),
      ENNReal.ofReal (gaussianProbeTrace T x ^ (-((2 * n : ℕ) : ℝ))) =
        ENNReal.ofReal ((gaussianProbeTrace T x ^ 2)⁻¹) ^ n := by
    filter_upwards [gaussianProbeTrace_ae_pos_of_pos h₀ T hT ht] with x hx
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, pow_mul, ← inv_pow,
      ENNReal.ofReal_pow (inv_nonneg.mpr (sq_nonneg _))]
  have h := mixed h₀ hB hb hT ht n
  rw [← lintegral_congr_ae heq] at h
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans
    (mul_le_mul_of_nonneg_left (gaussianProbeTrace_rpow_lintegral_le_gamma h₀ T hT ht
      (Or.inl (neg_nonpos.mpr (by positivity))) hpow) zero_le))
  filter_upwards [heq] with x hx
  rw [ENNReal.ofReal_mul (sq_nonneg _), hx]

open scoped ComplexConjugate Kronecker

variable {p d : ℕ}

/-- Move the closed label to the row index for all physical effects at once. -/
def swapRows : (Fin p × (Fin d × I)) ≃ Fin d × (Fin p × I) :=
  ⟨fun a ↦ (a.2.1, a.1, a.2.2), fun b ↦ (b.2.1, b.1, b.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [DecidableEq I] in
theorem traced (τ : Matrix I I ℂ) (x : Sample (Fin p × (Fin d × I))) :
    bornClosedSiteProbe τ none x =
      gaussianProbeTrace (closedDensity τ p) (reindexSample swapRows x) := by
  simp only [bornClosedSiteProbe, gaussianProbeTrace_closedDensity]
  let merge (a b : ℕ) : (Fin a × (Fin b × I)) ≃ Fin (a * b) × I :=
    (Equiv.prodAssoc (Fin a) (Fin b) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))
  change gaussianProbeTrace τ (reindexSample (merge p d) x) =
    gaussianProbeTrace τ (reindexSample (merge d p) (reindexSample swapRows x))
  unfold gaussianProbeTrace
  congr 3
  ext i j : 1
  simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, Nat.cast_mul]
  rw [mul_comm (p : ℂ) (d : ℂ)]
  congr 1
  rw [← finProdFinEquiv.sum_comp, ← (finProdFinEquiv : Fin d × Fin p ≃ _).sum_comp]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin p) (Fin d)) _ _ fun a ↦ ?_
  simp [coordinate_reindexSample, merge, swapRows]

omit [DecidableEq I] in
theorem projected (τ : Matrix I I ℂ) (ψ : Fin p → ℂ) (x : Sample (Fin p × (Fin d × I))) :
    bornClosedSiteProbe τ (some ψ) x =
      gaussianProbeTrace (Matrix.vecMulVec ψ (star ψ) ⊗ₖ τ) (reindexSample swapRows x) := by
  simp only [bornClosedSiteProbe, gaussianProbeTrace_closedDensity,
    closedTracedProbe_eq_closedWeightedProbe, closedWeightedProbe, Fintype.sum_unique,
    Nat.cast_one, inv_one, one_mul]
  unfold gaussianProbeTrace
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gaussianProbeMatrix_apply,
    gaussianSiteEntry, coordinate_closedRowBlock, coordinate_gaussianCollapsePhysical,
    coordinate_reindexSample, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  let e : (I × I × Fin d × Fin p × Fin p) ≃ ((Fin p × I) × (Fin p × I) × Fin d) :=
    ⟨fun a ↦ ((a.2.2.2.1, a.1), (a.2.2.2.2, a.2.1), a.2.2.1),
     fun a ↦ (a.1.2, a.2.1.2, a.2.2, a.1.1, a.2.1.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  simp only [e, Equiv.coe_fn_mk, swapRows, Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
  ring

omit [DecidableEq I] in
/-- A traced or projected effect can use the same row permutation, with
the physical effect absorbed into the input density. -/
theorem represent [NeZero p] (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ ψ, φ = some ψ → ∑ j, Complex.normSq (ψ j) = 1) :
    ∃ B : Matrix (Fin p × I) (Fin p × I) ℂ, B.PosSemidef ∧ B.trace = 1 ∧
      ∀ x : Sample (Fin p × (Fin d × I)),
        bornClosedSiteProbe τ φ x = gaussianProbeTrace B (reindexSample swapRows x) := by
  cases φ with
  | none =>
    have h : ((p : ℂ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg p))
    refine ⟨closedDensity τ p, h.kronecker hτ, ?_, traced τ⟩
    rw [closedDensity, Matrix.trace_kronecker, ht, mul_one, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  | some ψ =>
    refine ⟨Matrix.vecMulVec ψ (star ψ) ⊗ₖ τ,
      (posSemidef_vecMulVec_self_star ψ).kronecker hτ, ?_, projected τ ψ⟩
    rw [Matrix.trace_kronecker, ht, mul_one, Matrix.trace_vecMulVec]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      hφ ψ rfl, Complex.ofReal_one]

/-- The actual local numerator and denominator share the same physical draw.
The inverse moment keeps all `p*d` rows when the denominator is traced. -/
theorem closed [NeZero p] (hd : 0 < d) {B T : Matrix I I ℂ}
    (hB : B.PosSemidef) (hb : B.trace = 1) (hT : T.PosSemidef) (ht : T.trace = 1)
    (φ ψ : Option (Fin p → ℂ))
    (hφ : ∀ v, φ = some v → ∑ j, Complex.normSq (v j) = 1)
    (hψ : ∀ v, ψ = some v → ∑ j, Complex.normSq (v j) = 1)
    (n : ℕ) (hn : 2 * n < bornClosedSiteShape d ψ) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe B φ x ^ 2 *
      bornClosedSiteProbe T ψ x ^ (-((2 * n : ℕ) : ℝ))) ∂law (Fin p × (Fin d × I))) ≤
      ENNReal.ofReal (1 / (d : ℝ) + 1) * bornGammaMeanMoment (bornClosedSiteShape d ψ)
        (-((2 * n : ℕ) : ℝ)) := by
  obtain ⟨B', hB', hb', eB⟩ := represent (d := d) B hB hb φ hφ
  obtain ⟨T', hT', ht', eT⟩ := represent (d := d) T hT ht ψ hψ
  let W (x : Sample (Fin d × (Fin p × I))) := ENNReal.ofReal ((gaussianProbeTrace T' x ^ 2)⁻¹) ^ n
  let F (x : Sample (Fin d × (Fin p × I))) := ENNReal.ofReal (gaussianProbeTrace B' x ^ 2) * W x
  have h := mixed hd hB' hb' hT' ht' n
  have hmW : Measurable W := by unfold W; fun_prop
  have hmF : Measurable F := by unfold F; fun_prop
  have hr := reindexSample_measurePreserving (swapRows (p := p) (d := d) (I := I))
  rw [← hr.lintegral_comp hmF, ← hr.lintegral_comp hmW] at h
  have heq : ∀ᵐ x ∂law (Fin p × (Fin d × I)),
      ENNReal.ofReal (bornClosedSiteProbe T ψ x ^ (-((2 * n : ℕ) : ℝ))) =
        W (reindexSample swapRows x) := by
    filter_upwards [bornClosedSiteProbe_ae_pos hd T hT ht ψ hψ] with x hx
    unfold W
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, pow_mul, ← inv_pow,
      ENNReal.ofReal_pow (inv_nonneg.mpr (sq_nonneg _)), eT]
  have hpow : 0 < (bornClosedSiteShape d ψ : ℝ) + -((2 * n : ℕ) : ℝ) := by
    rw [← sub_eq_add_neg]
    exact sub_pos.mpr (by exact_mod_cast hn)
  rw [← lintegral_congr_ae heq] at h
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans
    (mul_le_mul_of_nonneg_left (bornClosedSiteProbe_rpow_lintegral_le_gamma hd T hT ht ψ hψ
      (Or.inl (neg_nonpos.mpr (by positivity))) hpow) zero_le))
  filter_upwards [heq] with x hx
  unfold F
  rw [ENNReal.ofReal_mul (sq_nonneg _), hx, eB]

end PEPSProofs.ReadoutBorn.MixedProbe
