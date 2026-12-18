import PEPSProofs.CheckerboardRayIntegrability

/-! The trace deficit of the Gaussian covariance on the selected rows and
the trace of the whitened reference input along a positive Laplace ray. -/

open scoped BigOperators ComplexConjugate ComplexOrder NNReal
open MeasureTheory QICLean.ComplexGaussian

namespace PEPSProofs.ReadoutBorn

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Eigenvalues of the Gaussian covariance after the Laplace tilt. -/
def checkerboardRayCovariance (eigenvalue : I → ℝ) (t : ℝ) (i : I) : ℝ := (1 + t * eigenvalue i)⁻¹

/-- The determinant's negative log derivative is the sum of the covariance
deficits on all Gaussian coordinates, with their multiplicities. -/
theorem checkerboardRay_logDeriv_eq_sum_deficits (eigenvalue : I → ℝ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    {t : ℝ} (ht : 0 ≤ t) :
    -t * deriv (checkerboardGaussianRayNormalizer eigenvalue) t / checkerboardGaussianRayNormalizer eigenvalue t =
      ∑ i, (1 - checkerboardRayCovariance eigenvalue t i) := by
  classical
  let g (i : I) := fun x : ℝ ↦ (1 + x * eigenvalue i)⁻¹
  let Z := checkerboardGaussianRayNormalizer eigenvalue
  have hp (i : I) : 0 < 1 + t * eigenvalue i :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg ht (heigenvalue i)))
  have hg (i : I) : HasDerivAt (g i) (-eigenvalue i / (1 + t * eigenvalue i) ^ 2) t := by
    have h := ((hasDerivAt_id t).mul_const (eigenvalue i)).const_add 1
    simpa only [g, id_eq, one_mul] using h.fun_inv (hp i).ne'
  have hZ : 0 < Z t := Finset.prod_pos fun i _ ↦ inv_pos.mpr (hp i)
  have hd := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hg i).deriv
  change deriv Z t = _ at hd
  change -t * deriv Z t / Z t = _
  rw [hd, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  let P := ∏ j ∈ (Finset.univ : Finset I).erase i, g j t
  have hProd : P * g i t = Z t := Finset.prod_erase_mul _ _ hi
  have hP : 0 < P := Finset.prod_pos fun j _ ↦ inv_pos.mpr (hp j)
  rw [← hProd, smul_eq_mul]
  change -t * (P * (-eigenvalue i / (1 + t * eigenvalue i) ^ 2)) / (P * (1 + t * eigenvalue i)⁻¹) =
    1 - (1 + t * eigenvalue i)⁻¹
  field_simp [(hp i).ne', hP.ne']
  ring

/-- The retained rows all have the same covariance. Their contribution
already bounds the trace deficit needed in the signed local moment. -/
theorem checkerboardRay_logDeriv_ge_selected_deficits (eigenvalue : J → ℝ) (μ : I → ℝ)
    (heigenvalue : ∀ j, 0 ≤ eigenvalue j) {k : ℕ} (rows : Fin k × I ↪ J)
    (hRows : ∀ q, eigenvalue (rows q) = μ q.2) {t : ℝ} (ht : 0 ≤ t) :
    (k : ℝ) * ∑ i, (1 - checkerboardRayCovariance μ t i) ≤
      -t * deriv (checkerboardGaussianRayNormalizer eigenvalue) t / checkerboardGaussianRayNormalizer eigenvalue t := by
  classical
  rw [checkerboardRay_logDeriv_eq_sum_deficits eigenvalue heigenvalue ht]
  let f (j : J) := 1 - checkerboardRayCovariance eigenvalue t j
  have hf (j : J) : 0 ≤ f j := by
    apply sub_nonneg.mpr
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (heigenvalue j)))
  have hSubset : (Finset.univ.image rows : Finset J) ⊆ Finset.univ := Finset.subset_univ _
  calc
    _ = ∑ q : Fin k × I, f (rows q) := by
      rw [Fintype.sum_prod_type]
      simp [f, checkerboardRayCovariance, hRows, nsmul_eq_mul]
      ring
    _ = ∑ j ∈ Finset.univ.image rows, f j := (Finset.sum_image rows.injective.injOn).symm
    _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg hSubset fun j _ _ ↦ hf j

/-- In a covariance eigenbasis these weighted entries are the trace of the
whitened input. `a` is the nonnegative diagonal of the positive reference. -/
def checkerboardRayWhitenedTrace (eigenvalue a : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, checkerboardRayCovariance eigenvalue t i * a i

theorem checkerboardRayWhitenedTrace_eq_trace [DecidableEq I] (eigenvalue : I → ℝ)
    (A : Matrix I I ℂ) (t : ℝ) :
    checkerboardRayWhitenedTrace eigenvalue (fun i ↦ (A i i).re) t =
      (Matrix.diagonal (fun i ↦ (checkerboardRayCovariance eigenvalue t i : ℂ)) * A).trace.re := by
  simp [checkerboardRayWhitenedTrace, Matrix.trace, Matrix.diagonal_mul, Complex.mul_re]

theorem measurable_checkerboardRayWhitenedTrace (eigenvalue a : I → ℝ) :
    Measurable (checkerboardRayWhitenedTrace eigenvalue a) := by
  unfold checkerboardRayWhitenedTrace checkerboardRayCovariance
  fun_prop

/-- The whitened reference trace times the determinant normalizer is exactly
the unnormalized tilted reference readout, evaluated on the same sample
as the combined denominator. The coefficient need not be diagonal. -/
theorem checkerboardRay_referenceMean [DecidableEq I] (eigenvalue : I → ℝ)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (A : I × I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) *
        (deletionRawQuadratic A g).re ∂law I) =
      checkerboardGaussianRayNormalizer eigenvalue t *
        checkerboardRayWhitenedTrace eigenvalue (fun i ↦ (A (i, i)).re) t := by
  let u (i : I) : ℝ≥0 := ⟨t * eigenvalue i, mul_nonneg ht (heigenvalue i)⟩
  let mass := ∏ i, (1 + t * eigenvalue i)
  have hPos (i : I) : 0 < 1 + t * eigenvalue i :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg ht (heigenvalue i)))
  have hMass : 0 < mass := Finset.prod_pos fun i _ ↦ hPos i
  have hNormalizer : checkerboardGaussianRayNormalizer eigenvalue t = mass⁻¹ := by
    simp only [checkerboardGaussianRayNormalizer, mass, Finset.prod_inv_distrib]
  have hu (i : I) : (u i : ℝ) = t * eigenvalue i := rfl
  have hWeight (g : Sample I) : deletionComplexTiltWeight u g =
      mass * Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) := by
    rw [deletionComplexTiltWeight, Finset.prod_mul_distrib, ← Real.exp_sum]
    simp only [hu, mass, checkerboardGaussianRayReadout, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc]
  have hMean := deletion_tilted_quadratic_mean A u
  simp_rw [hWeight, mul_assoc, integral_const_mul] at hMean
  change mass * (∫ g, Real.exp (-(t * checkerboardGaussianRayReadout eigenvalue g)) *
    (deletionRawQuadratic A g).re ∂law I) =
      checkerboardRayWhitenedTrace eigenvalue (fun i ↦ (A (i, i)).re) t at hMean
  rw [hNormalizer, ← hMean, inv_mul_cancel_left₀ hMass.ne']

/-- The spectral weight is also the trace of the state whitened on both
sides by the positive square root of the diagonal covariance. -/
theorem checkerboardRayWhitenedTrace_eq_sqrt_trace [DecidableEq I] (eigenvalue : I → ℝ)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (A : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let Csqrt := Matrix.diagonal (fun i ↦ (Real.sqrt (checkerboardRayCovariance eigenvalue t i) : ℂ))
    checkerboardRayWhitenedTrace eigenvalue (fun i ↦ (A i i).re) t = (Csqrt * A * Csqrt).trace.re := by
  intro Csqrt
  have hCov (i : I) : 0 ≤ checkerboardRayCovariance eigenvalue t i :=
    inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (heigenvalue i)))
  have hSquare : Csqrt * Csqrt = Matrix.diagonal (fun i ↦ (checkerboardRayCovariance eigenvalue t i : ℂ)) := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hCov i)]
  rw [Matrix.trace_mul_comm (Csqrt * A) Csqrt, ← Matrix.mul_assoc, hSquare]
  exact checkerboardRayWhitenedTrace_eq_trace eigenvalue A t

theorem checkerboardRayWhitenedTrace_antitone (eigenvalue a : I → ℝ)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (ha : ∀ i, 0 ≤ a i) :
    AntitoneOn (checkerboardRayWhitenedTrace eigenvalue a) (Set.Ici 0) := by
  intro x hx y _ hxy
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (ha i)
  apply inv_anti₀
  · exact zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hx (heigenvalue i)))
  · exact add_le_add_right (mul_le_mul_of_nonneg_right hxy (heigenvalue i)) _

theorem checkerboardRayWhitenedTrace_bounds (eigenvalue a : I → ℝ)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ checkerboardRayWhitenedTrace eigenvalue a t ∧ checkerboardRayWhitenedTrace eigenvalue a t ≤ ∑ i, a i := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (heigenvalue i)))) (ha i)
  · have h := checkerboardRayWhitenedTrace_antitone eigenvalue a heigenvalue ha (Set.self_mem_Ici) ht ht
    simpa [checkerboardRayWhitenedTrace, checkerboardRayCovariance] using h

/-- The signed rank-one correction in the covariance basis has a
nonpositive cross term with the negative covariance deficit. -/
theorem checkerboardRay_rankOne_signedNormSq_le [DecidableEq I] (d : I → ℝ) (v : I → ℂ)
    (hd : ∀ i, 0 ≤ d i) (hv : (∑ i, Complex.normSq (v i)) ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, ∑ j, Complex.normSq (((if i = j then -d i else 0 : ℝ) : ℂ) +
      (a : ℂ) * (v i * conj (v j)))) ≤ (∑ i, (d i) ^ 2) + a ^ 2 := by
  have hEntry (i j : I) : Complex.normSq (((if i = j then -d i else 0 : ℝ) : ℂ) +
      (a : ℂ) * (v i * conj (v j))) ≤
      (if i = j then (d i) ^ 2 else 0) + a ^ 2 * Complex.normSq (v i) * Complex.normSq (v j) := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.normSq_ofReal]
      nlinarith only [mul_nonneg (hd i) (mul_nonneg ha (Complex.normSq_nonneg (v i)))]
    · simp [hij, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc, pow_two]
  have hSum₀ : 0 ≤ ∑ i, Complex.normSq (v i) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)
  have hSumSq : (∑ i, Complex.normSq (v i)) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hSum₀ hv 2
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then (d i) ^ 2 else 0) +
         a ^ 2 * Complex.normSq (v i) * Complex.normSq (v j)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hEntry i j
    _ = (∑ i, (d i) ^ 2) + a ^ 2 * (∑ i, Complex.normSq (v i)) ^ 2 := by
      have hInner (i : I) : (∑ j, ((if i = j then (d i) ^ 2 else 0) +
          a ^ 2 * Complex.normSq (v i) * Complex.normSq (v j))) =
          (d i) ^ 2 + a ^ 2 * Complex.normSq (v i) * ∑ j, Complex.normSq (v j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      simp_rw [hInner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pow_two]
      ring
    _ ≤ _ := by linarith only [mul_le_of_le_one_right (sq_nonneg a) hSumSq]

/-- On a fixed mixed-denominator ray, the original joint Gaussian mass is
finite, the reference weight is its exact tilted trace, and the signed
radical contributes at most `373/100` times that mass. The full spectrum
includes the unused Gaussian rows as well as the retained block. -/
theorem checkerboardRay_retainedBlock_signedRadical [DecidableEq I] [DecidableEq J]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) (hTrace : 0 < M.trace.re)
    (eigenvalue : J → ℝ) (heigenvalue : ∀ j, 0 ≤ eigenvalue j)
    {k : ℕ} (hk : 4 ≤ k) (rows : Fin k × I ↪ J)
    (hRows : ∀ q, eigenvalue (rows q) = hM.isHermitian.eigenvalues q.2)
    (A : Matrix J J ℂ) (hA : A.PosSemidef) :
    let Y := checkerboardGaussianRayReadout eigenvalue
    let b := checkerboardRayWhitenedTrace eigenvalue (fun j ↦ (A j j).re)
    let ν := checkerboardRayJoint (law J) b Y
    let Z := checkerboardGaussianRayNormalizer eigenvalue
    let S (t : ℝ) := -t * deriv Z t / Z t
    let R (z : ℝ × Sample J) := Real.sqrt ((S z.1) ^ 2 + 4)
    (∀ t ≥ 0,
      (k : ℝ) * ∑ i, (1 - checkerboardRayCovariance hM.isHermitian.eigenvalues t i) ≤ S t ∧
      (∫ g, Real.exp (-(t * Y g)) *
        (deletionRawQuadratic (fun q ↦ A q.1 q.2) g).re ∂law J) = Z t * b t) ∧
    Integrable (checkerboardRayWeight b Y) (checkerboardRayBase (law J)) ∧
    Integrable R ν ∧ (∫ z, R z ∂ν) ≤ (373 / 100 : ℝ) * ∫ _ : ℝ × Sample J, (1 : ℝ) ∂ν := by
  intro Y b ν Z S R
  let a (j : J) := (A j j).re
  have ha (j : J) : 0 ≤ a j := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
  have hb : Measurable b := measurable_checkerboardRayWhitenedTrace eigenvalue a
  have hanti : AntitoneOn b (Set.Ici 0) := checkerboardRayWhitenedTrace_antitone eigenvalue a heigenvalue ha
  have hb₀ (t : ℝ) (ht : t ∈ Set.Ici 0) : 0 ≤ b t :=
    (checkerboardRayWhitenedTrace_bounds eigenvalue a heigenvalue ha ht).1
  have hbB (t : ℝ) (ht : t ∈ Set.Ici 0) : b t ≤ ∑ j, a j :=
    (checkerboardRayWhitenedTrace_bounds eigenvalue a heigenvalue ha ht).2
  obtain ⟨hPositive, hMass⟩ := checkerboardGaussianRayWeight_integrable_of_retained_block
    M hM hTrace eigenvalue heigenvalue rows (by simpa using hk) hRows hb
    (fun t ht ↦ hb₀ t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le))
    (fun t ht ↦ hbB t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le))
  refine ⟨fun t ht ↦ ⟨checkerboardRay_logDeriv_ge_selected_deficits eigenvalue
      hM.isHermitian.eigenvalues heigenvalue rows hRows ht,
    checkerboardRay_referenceMean eigenvalue heigenvalue (fun q ↦ A q.1 q.2) ht⟩, hMass, ?_⟩
  exact checkerboardGaussianRay_sqrt_normalizerLogDeriv_integral_le
    heigenvalue hPositive hb hanti hb₀ hbB hMass

end

end PEPSProofs.ReadoutBorn
