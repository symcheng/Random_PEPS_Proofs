import PEPSProofs.GaussianDeletion
import PEPSProofs.GaussianLogProbe
import QICLean.Analysis.TraceDistance

/-!
# The scalar trace numerator

The scalar trace uses the identity on the Gaussian rows. Under a rank-one
tilt, all variances off one input column are one, so the exceptional
diagonal coefficient is isolated explicitly.
-/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix NNReal

namespace PEPSProofs

variable {R I : Type*} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]

/-- The scalar insertion with coefficient matrix `B`, divided by the row count. -/
noncomputable def deletionScalarQuadratic (B : I × I → ℂ) (g : Sample (R × I)) : ℂ :=
  deletionRawQuadratic (deletionRowCoefficient (fun r : R × R => if r.1 = r.2 then 1 else 0) B) g

/-- Exact scalar second moment at a diagonal Gaussian tilt, including its
nonzero tilted mean. The Gaussian rows give the factor `1/k`. -/
theorem deletion_tilted_scalar_exact (B : I × I → ℂ) (u : I → ℝ≥0)
    (hR : 0 < Fintype.card R) :
    (∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g *
      Complex.normSq (deletionScalarQuadratic B g) ∂law (R × I)) =
      (∑ j : I × I, (1 + (u j.1 : ℝ))⁻¹ * (1 + (u j.2 : ℝ))⁻¹ * Complex.normSq (B j)) /
        (Fintype.card R : ℝ) +
        Complex.normSq (∑ j : I, (↑((1 + (u j : ℝ))⁻¹) : ℂ) * B (j, j)) := by
  let k : ℝ := Fintype.card R
  have hk : 0 < k := Nat.cast_pos.mpr hR
  let H (r : R × R) : ℂ := if r.1 = r.2 then 1 else 0
  let C := deletionRowCoefficient H B
  let v (i : I) := (1 + (u i : ℝ))⁻¹
  have hTrace : (∑ j : R × I, (↑(v j.2) : ℂ) * C (j, j)) =
      ∑ i : I, (↑(v i) : ℂ) * B (i, i) := by
    rw [Fintype.sum_prod_type]
    simp only [C, deletionRowCoefficient, H, ite_true, one_mul, ← mul_div_assoc,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div]
    have hkC : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    field_simp
  have hScale : (∑ a : (R × I) × (R × I), v a.1.2 * v a.2.2 * Complex.normSq (C a)) =
      (∑ j : I × I, v j.1 * v j.2 * Complex.normSq (B j)) / k := by
    calc
      _ = ∑ q : (R × R) × (I × I), if q.1.1 = q.1.2 then
          v q.2.1 * v q.2.2 * Complex.normSq (B q.2) / k ^ 2 else 0 := by
        apply Fintype.sum_equiv (Equiv.prodProdProdComm R I R I)
        intro a
        simp only [C, deletionRowCoefficient, H, Equiv.prodProdProdComm]
        by_cases h : a.1.1 = a.2.1
        · simp [h, Complex.normSq_natCast, k, pow_two, mul_div_assoc]
        · simp [h]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_div]
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change k * (_ / k ^ 2) = _ / k
        field_simp
  unfold deletionScalarQuadratic
  have h := deletion_tilted_quadratic_exact C (fun j : R × I => u j.2)
  change _ = (∑ a : (R × I) × (R × I), v a.1.2 * v a.2.2 * Complex.normSq (C a)) +
    Complex.normSq (∑ j : R × I, (↑(v j.2) : ℂ) * C (j, j)) at h
  rw [h, hScale, hTrace]

/-- The exact diagonal shift of a trace-free scalar observable. Under the
rank-one tilt only the selected diagonal coordinate contributes to the mean. -/
theorem deletion_scalar_rank_one_mean (B : I × I → ℂ) (hTr : ∑ j, B (j, j) = 0)
    (i : I) (v : ℝ) :
    (∑ j : I, (↑(if j = i then v else 1) : ℂ) * B (j, j)) = (↑(v - 1) : ℂ) * B (i, i) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : (∑ j ∈ Finset.univ.erase i, (↑(if j = i then v else 1) : ℂ) * B (j, j)) =
      ∑ j ∈ Finset.univ.erase i, B (j, j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hRest]
  have hSum : B (i, i) + ∑ j ∈ Finset.univ.erase i, B (j, j) = 0 := by
    exact (Finset.add_sum_erase Finset.univ (fun j => B (j, j)) (Finset.mem_univ i)).trans hTr
  simp only [ite_true, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination hSum

/-- One-column tilt bound. All off-exceptional coefficients pay at most
`1/k`, and the exceptional `(i,i)` coefficient retains its exact variance
plus squared shifted mean. -/
theorem deletion_scalar_rank_one_tilt_bound (B : I × I → ℂ) (hTr : ∑ j, B (j, j) = 0)
    (hR : 0 < Fintype.card R) (i : I) (a : ℝ≥0) :
    (∫ g, deletionComplexTiltWeight (fun j : R × I => if j.2 = i then a else 0) g *
      Complex.normSq (deletionScalarQuadratic B g) ∂law (R × I)) ≤
      (∑ j ∈ Finset.univ.erase (i, i), Complex.normSq (B j)) / (Fintype.card R : ℝ) +
        ((1 + (a : ℝ))⁻¹ ^ 2 / Fintype.card R + (1 - (1 + (a : ℝ))⁻¹) ^ 2) *
          Complex.normSq (B (i, i)) := by
  let u (j : I) := if j = i then a else 0
  let v : ℝ := (1 + (a : ℝ))⁻¹
  let v' (j : I) := if j = i then v else 1
  let k : ℝ := Fintype.card R
  have hk : 0 < k := Nat.cast_pos.mpr hR
  have hu (j : I) : (1 + (u j : ℝ))⁻¹ = v' j := by
    by_cases h : j = i <;> simp [u, v', v, h]
  have hv0 : 0 ≤ v := by unfold v; positivity
  have hv1 : v ≤ 1 := by
    unfold v
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right a.coe_nonneg)
  have hv'0 (j : I) : 0 ≤ v' j := by by_cases h : j = i <;> simp [v', h, hv0]
  have hv'1 (j : I) : v' j ≤ 1 := by by_cases h : j = i <;> simp [v', h, hv1]
  have hExact := deletion_tilted_scalar_exact B u hR
  simp_rw [hu] at hExact
  have hMean : (∑ j : I, (↑(v' j) : ℂ) * B (j, j)) = (↑(v - 1) : ℂ) * B (i, i) :=
    deletion_scalar_rank_one_mean B hTr i v
  have hSplit : (∑ j : I × I, v' j.1 * v' j.2 * Complex.normSq (B j)) =
      (∑ j ∈ Finset.univ.erase (i, i), v' j.1 * v' j.2 * Complex.normSq (B j)) +
      v ^ 2 * Complex.normSq (B (i, i)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (i, i))]
    simp [v', pow_two]
  rw [hMean, hSplit] at hExact
  change _ ≤ (∑ j ∈ Finset.univ.erase (i, i), Complex.normSq (B j)) / k +
    (v ^ 2 / k + (1 - v) ^ 2) * Complex.normSq (B (i, i))
  rw [hExact]
  have hOff : (∑ j ∈ Finset.univ.erase (i, i), v' j.1 * v' j.2 * Complex.normSq (B j)) ≤
      ∑ j ∈ Finset.univ.erase (i, i), Complex.normSq (B j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
    simpa using mul_le_mul (hv'1 j.1) (hv'1 j.2) (hv'0 j.2) (by norm_num : 0 ≤ (1 : ℝ))
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  have h := div_le_div_of_nonneg_right hOff hk.le
  rw [add_div]
  change (∑ j ∈ Finset.univ.erase (i, i), v' j.1 * v' j.2 * Complex.normSq (B j)) / k +
    v ^ 2 * Complex.normSq (B (i, i)) / k + (v - 1) * (v - 1) * Complex.normSq (B (i, i)) ≤ _
  calc
    _ = (∑ j ∈ Finset.univ.erase (i, i), v' j.1 * v' j.2 * Complex.normSq (B j)) / k +
      (v ^ 2 / k + (1 - v) ^ 2) * Complex.normSq (B (i, i)) := by ring
    _ ≤ _ := add_le_add h le_rfl

omit [DecidableEq R] in
private theorem deletion_column_eq_trace (g : Sample (R × I)) (i : I) :
    deletionColumnReadout g i = deletionTraceReadout (fun j => if j = i then 1 else 0) g := by
  rw [deletionTraceReadout_eq_column_average]
  simp [ite_mul]

omit [DecidableEq R] in
private theorem deletion_column_pos (hR : 0 < Fintype.card R) (i : I) :
    ∀ᵐ g ∂law (R × I), 0 < deletionColumnReadout g i := by
  simp_rw [deletion_column_eq_trace (i := i)]
  exact deletion_trace_readout_ae_pos (fun j => if j = i then 1 else 0)
    (fun j => by split <;> norm_num) (by simp) hR

/-- The scalar trace reciprocal-square estimate for one actual Gaussian
column. The constants come from the exact rank-one reference integral. -/
theorem deletion_scalar_column_inverse_second (B : I × I → ℂ) (hTr : ∑ j, B (j, j) = 0)
    (hR : 2 < Fintype.card R) (i : I) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic B g) *
      (deletionColumnReadout g i ^ 2)⁻¹) ∂law (R × I)) ≤
      ENNReal.ofReal (((Fintype.card R : ℝ) + 2) /
        (((Fintype.card R : ℝ) - 1) * ((Fintype.card R : ℝ) - 2)) *
          ∑ j : I × I, Complex.normSq (B j)) := by
  let k : ℝ := Fintype.card R
  have hk₂ : 2 < k := by change (2 : ℝ) < (Fintype.card R : ℝ); exact_mod_cast hR
  have hk : 0 < k := by linarith
  have hk₁ : 0 < k - 1 := by linarith
  let μ := law (R × I)
  let z (g : Sample (R × I)) := deletionColumnReadout g i
  let f (g : Sample (R × I)) := Complex.normSq (deletionScalarQuadratic B g)
  let off := ∑ j ∈ Finset.univ.erase (i, i), Complex.normSq (B j)
  let M : ℝ := off / k
  let diag := Complex.normSq (B (i, i))
  let density (t : ℝ) := (1 + t / k) ^ (-k)
  let coeff (t : ℝ) := (1 + t / k)⁻¹ ^ 2 / k + (1 - (1 + t / k)⁻¹) ^ 2
  have hoff : 0 ≤ off := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (B j)
  have hM : 0 ≤ M := div_nonneg hoff hk.le
  have hDiag : 0 ≤ diag := Complex.normSq_nonneg _
  have hf0 (g : Sample (R × I)) : 0 ≤ f g := Complex.normSq_nonneg _
  have hCoord (j : R × I) : Measurable (coordinate j : Sample (R × I) → ℂ) := by
    change Measurable (fun g => coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  have hz : Measurable z := by simp only [z, deletionColumnReadout, norm_coordinate_sq]; fun_prop
  have hf : Measurable f := by simp only [f, deletionScalarQuadratic, deletionRawQuadratic]; fun_prop
  have hMem : MemLp (deletionScalarQuadratic B : Sample (R × I) → ℂ) 2 μ := by
    change MemLp (fun g => deletionScalarQuadratic B g) 2 μ
    simp only [deletionScalarQuadratic, deletionRawQuadratic]
    exact memLp_finsetSum _ fun a _ => (memLp_coordinate_mul_conj a.1 a.2).const_mul _
  have hfInt : Integrable f μ := by
    simpa only [f, Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq
  have hPos : ∀ᵐ g ∂μ, 0 < z g := deletion_column_pos (by omega) i
  have hT (t : ℝ) (ht : 0 ≤ t) :
      (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ) ≤
        ENNReal.ofReal (density t * (M + coeff t * diag)) := by
    let a : ℝ≥0 := ⟨t / k, div_nonneg ht hk.le⟩
    let u (j : I) := if j = i then a else 0
    let e (g : Sample (R × I)) := Real.exp (-(t * z g))
    let mass := (1 + t / k) ^ Fintype.card R
    have hBase : 0 < 1 + t / k := by positivity
    have hMass : 0 < mass := pow_pos hBase _
    have hMassInv : mass⁻¹ = density t := by
      dsimp only [mass, density]
      rw [Real.rpow_neg hBase.le, Real.rpow_natCast]
    have hU (j : I) : (u j : ℝ) = if j = i then t / k else 0 := by
      by_cases h : j = i
      · rw [show u j = a by simp [u, h], ite_eq_left h]
        rfl
      · simp [u, h]
    have hProduct : (∏ j : R × I, (1 + (u j.2 : ℝ))) = mass := by
      have hi : (∏ j : I, (1 + (u j : ℝ))) = 1 + t / k := by
        rw [Finset.prod_eq_single i]
        · simp [hU]
        · intro j _ hji
          simp [hU, hji]
        · simp
      rw [Fintype.prod_prod_type]
      simp [hi, mass]
    have hExponent (g : Sample (R × I)) :
        (∑ j : R × I, -(u j.2 : ℝ) * ‖coordinate j g‖ ^ 2) = -(t * z g) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hU, neg_ite, ite_mul, neg_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      unfold z deletionColumnReadout
      rw [← Finset.mul_sum]
      ring
    have hWeight (g : Sample (R × I)) : deletionComplexTiltWeight (fun j : R × I => u j.2) g = mass * e g := by
      rw [deletionComplexTiltWeight, Finset.prod_mul_distrib, hProduct, ← Real.exp_sum, hExponent]
    have hTilt := deletion_scalar_rank_one_tilt_bound B hTr (by omega : 0 < Fintype.card R) i a
    change (∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g ∂μ) ≤
      M + coeff t * diag at hTilt
    have hReal : (∫ g, f g * e g ∂μ) ≤ density t * (M + coeff t * diag) := by
      apply (mul_le_mul_iff_right₀ hMass).mp
      calc
        mass * (∫ g, f g * e g ∂μ) =
            ∫ g, deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g ∂μ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun g => by
            change mass * (f g * e g) = deletionComplexTiltWeight (fun j : R × I => u j.2) g * f g
            rw [hWeight]
            ring
        _ ≤ M + coeff t * diag := hTilt
        _ = _ := by rw [← hMassInv, ← mul_assoc, mul_inv_cancel₀ hMass.ne', one_mul]
    have he0 (g : Sample (R × I)) : 0 ≤ e g := Real.exp_nonneg _
    have heMeas : Measurable e := by unfold e; fun_prop
    have hfeInt : Integrable (fun g => f g * e g) μ := by
      refine hfInt.mono' (hf.mul heMeas).aestronglyMeasurable ?_
      filter_upwards [hPos] with g hg
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 g) (he0 g))]
      exact mul_le_of_le_one_right (hf0 g) (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg ht hg.le]))
    change (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (e g) ∂μ) ≤ _
    have hfe (g : Sample (R × I)) : ENNReal.ofReal (f g) * ENNReal.ofReal (e g) =
        ENNReal.ofReal (f g * e g) := (ENNReal.ofReal_mul (hf0 g)).symm
    simp_rw [hfe]
    rw [← ofReal_integral_eq_lintegral_ofReal hfeInt (ae_of_all _ fun g => mul_nonneg (hf0 g) (he0 g))]
    exact ENNReal.ofReal_le_ofReal hReal
  have hPoint (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal t * ENNReal.ofReal (density t * (M + coeff t * diag)) =
        ENNReal.ofReal M * (ENNReal.ofReal t * ENNReal.ofReal (density t)) +
          ENNReal.ofReal diag * ENNReal.ofReal (t * density t * coeff t) := by
    have ht' := ht.le
    have hDensity : 0 ≤ density t := by unfold density; positivity
    have hCoeff : 0 ≤ coeff t := by unfold coeff; positivity
    have hMul : ENNReal.ofReal t * ENNReal.ofReal (density t) = ENNReal.ofReal (t * density t) :=
      (ENNReal.ofReal_mul ht').symm
    rw [hMul, ← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hDiag,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hMeas : Measurable (fun t : ℝ => ENNReal.ofReal diag * ENNReal.ofReal (t * density t * coeff t)) := by
    simp only [density, coeff]
    fun_prop
  change (∫⁻ g, ENNReal.ofReal (f g * (z g ^ 2)⁻¹) ∂μ) ≤ _
  simp_rw [ENNReal.ofReal_mul (hf0 _)]
  rw [deletion_weighted_inverse_laplace μ z (fun g => ENNReal.ofReal (f g)) hz hf.ennreal_ofReal hPos]
  calc
    _ ≤ ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal M * (ENNReal.ofReal t * ENNReal.ofReal (density t)) +
        ENNReal.ofReal diag * ENNReal.ofReal (t * density t * coeff t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hPoint t (Set.mem_Ioi.mp ht)]
      exact mul_le_mul_of_nonneg_left (hT t (Set.mem_Ioi.mp ht).le) zero_le
    _ = ENNReal.ofReal M * ENNReal.ofReal (k ^ 2 / ((k - 1) * (k - 2))) +
        ENNReal.ofReal diag * ENNReal.ofReal ((k + 2) / ((k - 1) * (k - 2))) := by
      rw [lintegral_add_right _ hMeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg₂ (fun x y => ENNReal.ofReal M * x + ENNReal.ofReal diag * y)
        (deletion_scaled_reference_lintegral hk₂) (deletion_scaled_reference_diagonal_lintegral hk₂)
    _ ≤ _ := by
      have hk₂' : 0 < k - 2 := sub_pos.mpr hk₂
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hDiag,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change M * (k ^ 2 / ((k - 1) * (k - 2))) + diag * ((k + 2) / ((k - 1) * (k - 2))) ≤
        (k + 2) / ((k - 1) * (k - 2)) * ∑ j, Complex.normSq (B j)
      have hsum : off + diag = ∑ j, Complex.normSq (B j) :=
        Finset.sum_erase_add Finset.univ (fun j => Complex.normSq (B j)) (Finset.mem_univ (i, i))
      rw [← hsum]
      unfold M
      field_simp [hk.ne', hk₁.ne', hk₂'.ne']
      nlinarith only [hoff]

/-- The scalar Gaussian inverse-square estimate used in `fd:eq:branchscalar`,
with the original normalized trace readout in the denominator. -/
theorem deletion_scalar_inverse_second (B : I × I → ℂ) (hTr : ∑ j, B (j, j) = 0)
    (eigenvalue : I → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hSum : ∑ i, eigenvalue i = 1) (hR : 2 < Fintype.card R) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic B g) *
      (deletionTraceReadout eigenvalue g ^ 2)⁻¹) ∂law (R × I)) ≤
      ENNReal.ofReal (((Fintype.card R : ℝ) + 2) /
        (((Fintype.card R : ℝ) - 1) * ((Fintype.card R : ℝ) - 2)) *
          ∑ j : I × I, Complex.normSq (B j)) := by
  let μ := law (R × I)
  let f (g : Sample (R × I)) := Complex.normSq (deletionScalarQuadratic B g)
  let z (g : Sample (R × I)) := deletionTraceReadout eigenvalue g
  let K := ENNReal.ofReal (((Fintype.card R : ℝ) + 2) /
    (((Fintype.card R : ℝ) - 1) * ((Fintype.card R : ℝ) - 2)) *
      ∑ j : I × I, Complex.normSq (B j))
  have hf0 (g : Sample (R × I)) : 0 ≤ f g := Complex.normSq_nonneg _
  have hPos : ∀ᵐ g ∂μ, ∀ i, 0 < deletionColumnReadout g i := by
    rw [ae_all_iff]
    exact fun _ => deletion_column_pos (by omega) _
  have hCoord (j : R × I) : Measurable (coordinate j : Sample (R × I) → ℂ) := by
    change Measurable (fun g => coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  have hMeas (i : I) : Measurable (fun g => ENNReal.ofReal (f g * (deletionColumnReadout g i ^ 2)⁻¹)) := by
    simp only [f, deletionScalarQuadratic, deletionRawQuadratic, deletionColumnReadout]
    fun_prop
  change (∫⁻ g, ENNReal.ofReal (f g * (z g ^ 2)⁻¹) ∂μ) ≤ K
  calc
    _ ≤ ∫⁻ g, ∑ i, ENNReal.ofReal (eigenvalue i) *
        ENNReal.ofReal (f g * (deletionColumnReadout g i ^ 2)⁻¹) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with g hg
      have hJ := mul_le_mul_of_nonneg_left
        (deletion_inverse_second_le_column_average eigenvalue g hEigenvalue hSum hg) (hf0 g)
      rw [Finset.mul_sum] at hJ
      have hPe (i : I) : ENNReal.ofReal (eigenvalue i) *
          ENNReal.ofReal (f g * (deletionColumnReadout g i ^ 2)⁻¹) =
            ENNReal.ofReal (f g * (eigenvalue i * (deletionColumnReadout g i ^ 2)⁻¹)) := by
        rw [← ENNReal.ofReal_mul (hEigenvalue i), mul_left_comm]
      simp_rw [hPe]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (hf0 g) (mul_nonneg (hEigenvalue i) (by positivity)))]
      exact ENNReal.ofReal_le_ofReal hJ
    _ ≤ ∑ i, ENNReal.ofReal (eigenvalue i) * K := by
      have hWeighted (i : I) : Measurable (fun g => ENNReal.ofReal (eigenvalue i) *
          ENNReal.ofReal (f g * (deletionColumnReadout g i ^ 2)⁻¹)) := measurable_const.mul (hMeas i)
      rw [lintegral_finsetSum _ fun i _ => hWeighted i]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_const_mul _ (hMeas i)]
      exact mul_le_mul_of_nonneg_left (deletion_scalar_column_inverse_second B hTr hR i) zero_le
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hEigenvalue i), hSum,
        ENNReal.ofReal_one, one_mul]

/-- The scalar deletion estimate as an ordinary expectation of the normalized
complex readout, in an eigenbasis of the density in the denominator. -/
theorem deletion_scalar_integral_bound (B : I × I → ℂ) (hTr : ∑ j, B (j, j) = 0)
    (eigenvalue : I → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hSum : ∑ i, eigenvalue i = 1) (hR : 2 < Fintype.card R) :
    let f := fun g : Sample (R × I) =>
      Complex.normSq (deletionScalarQuadratic B g / (deletionTraceReadout eigenvalue g : ℂ))
    Integrable f (law (R × I)) ∧ (∫ g, f g ∂law (R × I)) ≤
      ((Fintype.card R : ℝ) + 2) / (((Fintype.card R : ℝ) - 1) * ((Fintype.card R : ℝ) - 2)) *
        ∑ j : I × I, Complex.normSq (B j) := by
  intro f
  have hk : (2 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast hR
  have hk₁ : 0 < (Fintype.card R : ℝ) - 1 := by linarith
  have hk₂ : 0 < (Fintype.card R : ℝ) - 2 := sub_pos.mpr hk
  have hCoord (j : R × I) : Measurable (coordinate j : Sample (R × I) → ℂ) := by
    change Measurable (fun g => coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  have hf : Measurable f := by
    simp only [f, deletionScalarQuadratic, deletionRawQuadratic, deletionTraceReadout]
    fun_prop
  apply deletion_integrable_and_integral_le hf (fun _ => Complex.normSq_nonneg _)
    (mul_nonneg (div_nonneg (by positivity) (mul_nonneg hk₁.le hk₂.le))
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  simp only [f, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
  simpa only [div_eq_mul_inv] using deletion_scalar_inverse_second B hTr eigenvalue hEigenvalue hSum hR

omit [DecidableEq I] in
/-- Match the scalar numerator with the full complex trace pairing of the
sample covariance. The coefficient indexed by sample entries `(i,j)` is `B j i`. -/
theorem deletionScalarQuadratic_eq_trace_probe {p : ℕ} (B : Matrix I I ℂ) (g : Sample (Fin p × I)) :
    deletionScalarQuadratic (fun i : I × I => B i.2 i.1) g = (B * gaussianProbeMatrix g).trace := by
  classical
  let perm : (Fin p × I) × (Fin p × I) ≃ (I × I) × (Fin p × Fin p) :=
    { toFun := fun q => ((q.1.2, q.2.2), q.1.1, q.2.1)
      invFun := fun q => ((q.2.1, q.1.1), q.2.2, q.1.2)
      left_inv := by rintro ⟨⟨r, i⟩, ⟨s, j⟩⟩; rfl
      right_inv := by rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩; rfl }
  let entry (ij : I × I) (r : Fin p) :=
    B ij.2 ij.1 * (coordinate (r, ij.1) g * conj (coordinate (r, ij.2) g)) / (p : ℂ)
  calc
    _ = ∑ q : (I × I) × (Fin p × Fin p), if q.2.1 = q.2.2 then entry q.1 q.2.1 else 0 := by
      unfold deletionScalarQuadratic deletionRawQuadratic
      refine Fintype.sum_equiv perm _ _ fun q => ?_
      simp only [perm, Equiv.coe_fn_mk, deletionRowCoefficient, Fintype.card_fin]
      by_cases h : q.1.1 = q.2.1
      · have hCoordinate : coordinate q.2 g = coordinate (q.1.1, q.2.2) g :=
          congrArg (fun s => coordinate (s, q.2.2) g) h.symm
        rw [ite_eq_left h, ite_eq_left h, one_mul, hCoordinate]
        change B q.2.2 q.1.2 / (p : ℂ) *
          (coordinate (q.1.1, q.1.2) g * conj (coordinate (q.1.1, q.2.2) g)) = _
        unfold entry
        ring
      · simp [h]
    _ = ∑ ij : I × I, ∑ r : Fin p, entry ij r := by
      rw [Fintype.sum_prod_type]
      congr 1
      funext ij
      simp [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gaussianProbeMatrix_apply,
        gaussianSiteEntry, entry, div_eq_mul_inv]
      refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- The diagonal deletion denominator agrees with the trace of the sample covariance. -/
theorem deletionTraceReadout_eq_probe {p : ℕ} (w : I → ℝ) (g : Sample (Fin p × I)) :
    deletionTraceReadout w g = gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) g := by
  classical
  rw [deletionTraceReadout_eq_column_average]
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Complex.re_sum, Complex.re_ofReal_mul, gaussianProbeMatrix_apply, gaussianSiteEntry,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re, deletionColumnReadout, Fintype.card_fin]

private theorem deletion_unitary_conj_trace (U : Matrix.unitaryGroup I ℂ) (B : Matrix I I ℂ) :
    ((U : Matrix I I ℂ)ᴴ * B * (U : Matrix I I ℂ)).trace = B.trace := by
  rw [Matrix.trace_mul_cycle, show (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 from
    Unitary.coe_mul_star_self U, Matrix.one_mul]

private theorem deletion_probe_trace_rotate {p : ℕ} (U : Matrix.unitaryGroup I ℂ)
    (B : Matrix I I ℂ) (g : Sample (Fin p × I)) :
    (((U : Matrix I I ℂ)ᴴ * B * (U : Matrix I I ℂ)) *
      gaussianProbeMatrix (gaussianRotateRows p U g)).trace = (B * gaussianProbeMatrix g).trace := by
  rw [gaussianProbeMatrix_rotate, ← deletion_unitary_conj_trace U (B * gaussianProbeMatrix g)]
  let V := (U : Matrix I I ℂ)
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  congr 1
  calc
    (Vᴴ * B * V) * (Vᴴ * gaussianProbeMatrix g * V) =
        (Vᴴ * B) * (V * Vᴴ) * (gaussianProbeMatrix g * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc, V]

omit [DecidableEq I] in
private theorem deletion_sum_normSq_eq_trace (B : Matrix I I ℂ) :
    (∑ j : I × I, Complex.normSq (B j.2 j.1)) = (Bᴴ * B).trace.re := by
  rw [Fintype.sum_prod_type, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq]
  simp only [Complex.normSq_eq_norm_sq]

/-- Unitary conjugation preserves the sum of squared matrix-entry norms. -/
theorem deletion_unitary_conj_frobenius_sq (U : Matrix.unitaryGroup I ℂ) (B : Matrix I I ℂ) :
    (∑ j : I × I, Complex.normSq (((U : Matrix I I ℂ)ᴴ * B * (U : Matrix I I ℂ)) j.2 j.1)) =
      ∑ j : I × I, Complex.normSq (B j.2 j.1) := by
  let V := (U : Matrix I I ℂ)
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  simp only [deletion_sum_normSq_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change (((Vᴴ * (Bᴴ * V)) * (Vᴴ * B * V)).trace).re = _
  have hProd : (Vᴴ * (Bᴴ * V)) * (Vᴴ * B * V) = Vᴴ * (Bᴴ * B) * V := calc
    _ = (Vᴴ * Bᴴ) * (V * Vᴴ) * (B * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hProd, deletion_unitary_conj_trace U (Bᴴ * B)]

/-- The scalar charge for a trace-zero insertion and an arbitrary density
denominator. The same standard circular complex sample is used in both
traces, including when the denominator density is singular. -/
theorem deletion_scalar_density_bound {p : ℕ} (hp : 2 < p) (B T : Matrix I I ℂ)
    (hB : B.trace = 0) (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    (∀ᵐ g ∂law (Fin p × I), 0 < gaussianProbeTrace T g) ∧
    let f := fun g : Sample (Fin p × I) =>
      Complex.normSq ((B * gaussianProbeMatrix g).trace / (gaussianProbeTrace T g : ℂ))
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) + 2) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) *
        ∑ j : I × I, Complex.normSq (B j.2 j.1) := by
  classical
  refine ⟨gaussianProbeTrace_ae_pos (by omega) T hT hTrace, ?_⟩
  let U := hT.isHermitian.eigenvectorUnitary
  let V := (U : Matrix I I ℂ)
  let w := hT.isHermitian.eigenvalues
  let B' := Vᴴ * B * V
  let D := Matrix.diagonal fun i => (w i : ℂ)
  let μ := law (Fin p × I)
  let R := gaussianRotateRows p U
  let f := fun g : Sample (Fin p × I) =>
    Complex.normSq ((B' * gaussianProbeMatrix g).trace / (gaussianProbeTrace D g : ℂ))
  have hD : Vᴴ * T * V = D := by
    have h := hT.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hw : ∀ i, 0 ≤ w i := hT.eigenvalues_nonneg
  have hSum : ∑ i, w i = 1 := by
    have h : T.trace.re = ∑ i, ((w i : ℂ)).re := by
      rw [← Complex.re_sum]
      exact congrArg Complex.re hT.isHermitian.trace_eq_sum_eigenvalues
    rw [hTrace, Complex.one_re] at h
    simpa only [Complex.ofReal_re] using h.symm
  have hB' : ∑ i, B' i i = 0 := (deletion_unitary_conj_trace U B).trans hB
  have hDiag := deletion_scalar_integral_bound (R := Fin p) (fun j => B' j.2 j.1) hB' w hw hSum (by simpa)
  simp only [deletionScalarQuadratic_eq_trace_probe, deletionTraceReadout_eq_probe, Fintype.card_fin] at hDiag
  change Integrable f μ ∧ _ at hDiag
  have hRotate (g : Sample (Fin p × I)) : f (R g) =
      Complex.normSq ((B * gaussianProbeMatrix g).trace / (gaussianProbeTrace T g : ℂ)) := by
    have hDen : gaussianProbeTrace D (R g) = gaussianProbeTrace T g := by
      rw [← hD]
      exact congrArg Complex.re (deletion_probe_trace_rotate U T g)
    simp only [f, hDen, show (B' * gaussianProbeMatrix (R g)).trace = _ from
      deletion_probe_trace_rotate U B g]
  have hRotation := gaussianRotateRows_measurePreserving p U
  have hMap : Integrable f (Measure.map R μ) := by rw [hRotation.map_eq]; exact hDiag.1
  have hComp : Integrable (fun g => f (R g)) μ :=
    (integrable_map_measure hMap.aestronglyMeasurable hRotation.aemeasurable).mp hMap
  refine ⟨by simpa only [hRotate] using hComp, ?_⟩
  calc
    _ = ∫ g, f (R g) ∂μ := by simp only [hRotate, μ]
    _ = ∫ g, f g ∂μ := by
      have h := integral_map hRotation.aemeasurable hMap.aestronglyMeasurable
      rw [hRotation.map_eq] at h
      exact h.symm
    _ ≤ _ := by
      convert hDiag.2 using 1
      rw [deletion_unitary_conj_frobenius_sq U B]

section SpectatorTrace

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The rectangular Gaussian matrix with the same sample as the scalar probe. -/
noncomputable def deletionGaussianRows {p : ℕ} (g : Sample (Fin p × I)) : Matrix (Fin p) I ℂ :=
  fun r i => coordinate (r, i) g

/-- One Gaussian deletion with the spectator register retained and before
tracing out the bath. The bath trace leaves the total trace unchanged. -/
noncomputable def deletionJointOutputFromRows {p : ℕ} (T : Matrix (I × S) (I × S) ℂ)
    (G : Matrix (Fin p) I ℂ) : Matrix (Fin p × S) (Fin p × S) ℂ :=
  let E := G ⊗ₖ (1 : Matrix S S ℂ)
  (p : ℝ)⁻¹ • (E * T * Eᴴ)

noncomputable def deletionJointOutput {p : ℕ} (T : Matrix (I × S) (I × S) ℂ)
    (g : Sample (Fin p × I)) : Matrix (Fin p × S) (Fin p × S) ℂ :=
  deletionJointOutputFromRows T (deletionGaussianRows g)

/-- Rotating the Gaussian rows and the spectator outputs intertwines the
joint output by the product of those rotations. Incoming virtual legs at
the deleted site are left untouched. -/
theorem deletionJointOutputFromRows_rotate {p : ℕ} (T : Matrix (I × S) (I × S) ℂ)
    (G : Matrix (Fin p) I ℂ) (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix S S ℂ) :
    let W := (1 : Matrix I I ℂ) ⊗ₖ V
    let UV := U ⊗ₖ V
    deletionJointOutputFromRows (W * T * Wᴴ) (U * G) =
      UV * deletionJointOutputFromRows T G * UVᴴ := by
  intro W UV
  let E := G ⊗ₖ (1 : Matrix S S ℂ)
  let E' := (U * G) ⊗ₖ (1 : Matrix S S ℂ)
  have hE : E' * W = UV * E := by
    simp only [E', W, UV, E, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hE' := congrArg Matrix.conjTranspose hE
  simp only [Matrix.conjTranspose_mul] at hE'
  change (p : ℝ)⁻¹ • (E' * (W * T * Wᴴ) * E'ᴴ) = UV * ((p : ℝ)⁻¹ • (E * T * Eᴴ)) * UVᴴ
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    _ = (E' * W) * T * (Wᴴ * E'ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, hE']; simp only [Matrix.mul_assoc]

/-- The exact traced deletion readout is invariant under the extra row and
spectator rotations, including for trace-zero insertions. -/
theorem deletionJointOutputFromRows_rotate_trace {p : ℕ} (T : Matrix (I × S) (I × S) ℂ)
    (G : Matrix (Fin p) I ℂ) (U : Matrix.unitaryGroup (Fin p) ℂ) (V : Matrix.unitaryGroup S ℂ) :
    let W := (1 : Matrix I I ℂ) ⊗ₖ (V : Matrix S S ℂ)
    (deletionJointOutputFromRows (W * T * Wᴴ) ((U : Matrix (Fin p) (Fin p) ℂ) * G)).trace =
      (deletionJointOutputFromRows T G).trace := by
  intro W
  let UV : Matrix.unitaryGroup (Fin p × S) ℂ :=
    ⟨(U : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (V : Matrix S S ℂ), Matrix.kronecker_mem_unitary U.property V.property⟩
  rw [deletionJointOutputFromRows_rotate]
  change ((UV : Matrix (Fin p × S) (Fin p × S) ℂ) * deletionJointOutputFromRows T G *
    (UV : Matrix (Fin p × S) (Fin p × S) ℂ)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle, show (UV : Matrix (Fin p × S) (Fin p × S) ℂ)ᴴ *
    (UV : Matrix (Fin p × S) (Fin p × S) ℂ) = 1 from Unitary.star_mul_self_of_mem UV.property,
    Matrix.one_mul]

omit [DecidableEq I] in
private theorem deletion_gaussian_gram {p : ℕ} (g : Sample (Fin p × I)) :
    (p : ℝ)⁻¹ • ((deletionGaussianRows g)ᴴ * deletionGaussianRows g) = (gaussianProbeMatrix g)ᵀ := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, deletionGaussianRows,
    Matrix.transpose_apply, gaussianProbeMatrix_apply, gaussianSiteEntry, Complex.star_def,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  exact Fintype.sum_congr _ _ fun r => mul_comm _ _

omit [DecidableEq I] in
/-- The scalar readout of the freshly exposed input depends only on its
marginal; the transpose records the row convention of `gaussianProbeMatrix`. -/
theorem deletionJointOutput_trace {p : ℕ} (T : Matrix (I × S) (I × S) ℂ) (g : Sample (Fin p × I)) :
    (deletionJointOutput T g).trace =
      ((Matrix.partialTraceRight T)ᵀ * gaussianProbeMatrix g).trace := by
  let G := deletionGaussianRows g
  let E := G ⊗ₖ (1 : Matrix S S ℂ)
  have hE : Eᴴ * E = (Gᴴ * G) ⊗ₖ (1 : Matrix S S ℂ) := by
    simp only [E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  change ((p : ℝ)⁻¹ • (E * T * Eᴴ)).trace = _
  rw [Matrix.trace_smul, Matrix.trace_mul_cycle, hE, Matrix.trace_mul_comm,
    ← Matrix.trace_partialTraceRight_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, deletion_gaussian_gram]
  simpa only [Matrix.transpose_transpose] using
    (Matrix.trace_transpose_mul (Matrix.partialTraceRight T) (gaussianProbeMatrix g)ᵀ).symm

omit [DecidableEq I] in
/-- Measurability of the scalar ratio for two joint deletion inputs. -/
theorem measurable_deletion_scalar_joint {p : ℕ} (T T' : Matrix (I × S) (I × S) ℂ) :
    Measurable (fun g : Sample (Fin p × I) => Complex.normSq
      ((deletionJointOutput (T - T') g).trace / ((deletionJointOutput T g).trace.re : ℂ))) := by
  simp only [deletionJointOutput_trace, ← deletionScalarQuadratic_eq_trace_probe, deletionScalarQuadratic,
    deletionRawQuadratic, coordinate_apply]
  fun_prop

/-- The local scalar charge for two actual joint inputs, expressed in the
Hilbert–Schmidt square of the input difference after the spectator trace. -/
theorem deletion_scalar_joint_bound {p : ℕ} (hp : 2 < p)
    (T T' : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) (hTrace : T.trace = 1) (hTrace' : T'.trace = 1) :
    (∀ᵐ g ∂law (Fin p × I), 0 < (deletionJointOutput T g).trace.re) ∧
    let f := fun g : Sample (Fin p × I) => Complex.normSq
      ((deletionJointOutput (T - T') g).trace / ((deletionJointOutput T g).trace.re : ℂ))
    Integrable f (law (Fin p × I)) ∧ (∫ g, f g ∂law (Fin p × I)) ≤
      ((p : ℝ) + 2) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) *
        ∑ j : I × I, Complex.normSq (Matrix.partialTraceRight (T - T') j.1 j.2) := by
  have hTr : (Matrix.partialTraceRight (T - T'))ᵀ.trace = 0 := by
    rw [Matrix.trace_transpose, Matrix.trace_partialTraceRight, Matrix.trace_sub, hTrace, hTrace', sub_self]
  have hTraceP : (Matrix.partialTraceRight T)ᵀ.trace = 1 := by
    rw [Matrix.trace_transpose, Matrix.trace_partialTraceRight, hTrace]
  simpa only [deletionJointOutput_trace, gaussianProbeTrace, Matrix.transpose_apply] using
    deletion_scalar_density_bound hp (Matrix.partialTraceRight (T - T'))ᵀ (Matrix.partialTraceRight T)ᵀ
      hTr hT.partialTraceRight.transpose hTraceP

end SpectatorTrace

end PEPSProofs
