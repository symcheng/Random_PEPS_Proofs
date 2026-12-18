import PEPSProofs.GaussianDeletionScalar

/-! A scalar quadratic insertion divided by a single power of its positive
Gaussian denominator. This inverse moment remains finite at two rows. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PEPSProofs

/-- Tonelli transfer for a single reciprocal, with an arbitrary measurable weight. -/
theorem deletion_weighted_inverse_first_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (z : Ω → ℝ) (F : Ω → ℝ≥0∞)
    (hz : Measurable z) (hF : Measurable F) (hPos : ∀ᵐ x ∂μ, 0 < z x) :
    (∫⁻ x, F x * ENNReal.ofReal ((z x)⁻¹) ∂μ) =
      ∫⁻ t : ℝ in Set.Ioi 0, ∫⁻ x, F x * ENNReal.ofReal (Real.exp (-(t * z x))) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioi 0)
  change _ = ∫⁻ t, (∫⁻ x, F x * ENNReal.ofReal (Real.exp (-(t * z x))) ∂μ) ∂ν
  rw [← lintegral_lintegral_swap
    (show AEMeasurable (fun a : Ω × ℝ ↦ F a.1 * ENNReal.ofReal (Real.exp (-(a.2 * z a.1)))) _ by
      fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hPos] with x hx
  have hExp : (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(t * z x)))) =
      ENNReal.ofReal ((z x)⁻¹) := by
    simp_rw [show ∀ t : ℝ, -(t * z x) = -z x * t by intro t; ring]
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0)
        (ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)),
      integral_exp_mul_Ioi (neg_neg_of_pos hx) 0]
    simp [one_div]
  rw [lintegral_const_mul _ (by fun_prop), hExp]

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}

private theorem frobeniusColumn_pos (hp : 0 < p) (i : I) :
    ∀ᵐ g : Sample (Fin p × I) ∂law (Fin p × I), 0 < deletionColumnReadout g i := by
  have hEq (g : Sample (Fin p × I)) :
      deletionColumnReadout g i = deletionTraceReadout (fun j ↦ if j = i then 1 else 0) g := by
    rw [deletionTraceReadout_eq_column_average]
    simp [ite_mul]
  simp_rw [hEq]
  exact deletion_trace_readout_ae_pos (fun j ↦ if j = i then 1 else 0)
    (fun _ ↦ by split <;> norm_num) (by simp) (by simpa using hp)

omit [DecidableEq I] in
private theorem frobeniusColumn_inverse (hp : 1 < p) (i : I) :
    (∫⁻ g : Sample (Fin p × I), ENNReal.ofReal ((deletionColumnReadout g i)⁻¹) ∂law (Fin p × I)) =
      ENNReal.ofReal ((p : ℝ) / (p - 1)) := by
  let c (g : Sample (Fin p × I)) := gaussianArrayColumns g i
  let f (x : Sample (Fin p)) := (gaussianColumnEnergy x / p)⁻¹
  have hm : MeasurePreserving c (law (Fin p × I)) (law (Fin p)) :=
    (measurePreserving_eval (fun _ : I ↦ law (Fin p)) i).comp (gaussianArrayColumns_measurePreserving p)
  have hEq (g : Sample (Fin p × I)) : (deletionColumnReadout g i)⁻¹ = f (c g) := by
    simp only [f, c, deletionColumnReadout, gaussianColumnEnergy, Fintype.card_fin, div_eq_mul_inv,
      coordinate_apply, gaussianArrayColumns]
    rw [mul_comm]
  have hNonneg (x : Sample (Fin p)) : 0 ≤ f x := by unfold f gaussianColumnEnergy; positivity
  have hf : Measurable f := by simp only [f, gaussianColumnEnergy, norm_coordinate_sq]; fun_prop
  simp_rw [hEq]
  rw [hm.lintegral_comp hf.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
    (gaussianColumn_inverse_mean hp).1 (ae_of_all _ hNonneg)]
  exact congrArg ENNReal.ofReal (gaussianColumn_inverse_mean hp).2

private theorem scalar_rank_one_tilt_frobenius (hp : 0 < p) (B : I × I → ℂ)
    (hTr : ∑ i, B (i, i) = 0) (i : I) (a : ℝ≥0) :
    (∫ g, deletionComplexTiltWeight (fun j : Fin p × I ↦ if j.2 = i then a else 0) g *
      Complex.normSq (deletionScalarQuadratic B g) ∂law (Fin p × I)) ≤
      ∑ j : I × I, Complex.normSq (B j) := by
  let v : ℝ := (1 + (a : ℝ))⁻¹
  have hv₀ : 0 ≤ v := by unfold v; positivity
  have hv₁ : v ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right a.coe_nonneg)
  have hk : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hk₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hk
  have hV : v ^ 2 ≤ v := by nlinarith only [mul_nonneg hv₀ (sub_nonneg.mpr hv₁)]
  have hW : (1 - v) ^ 2 ≤ 1 - v := by
    nlinarith only [mul_nonneg hv₀ (sub_nonneg.mpr hv₁)]
  have hCoeff : v ^ 2 / (p : ℝ) + (1 - v) ^ 2 ≤ 1 := by
    have h₁ : v ^ 2 / (p : ℝ) ≤ v ^ 2 := by
      apply (div_le_iff₀ hk₀).mpr
      exact le_mul_of_one_le_right (sq_nonneg v) hk
    linarith only [hV, hW, h₁]
  let off := ∑ j ∈ Finset.univ.erase (i, i), Complex.normSq (B j)
  have hoff : 0 ≤ off := Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (B j)
  have hOffDiv : off / (p : ℝ) ≤ off := by
    exact (div_le_iff₀ hk₀).mpr (le_mul_of_one_le_right hoff hk)
  have h := deletion_scalar_rank_one_tilt_bound (R := Fin p) B hTr (by simpa using hp) i a
  simp only [Fintype.card_fin] at h
  change _ ≤ off / (p : ℝ) + (v ^ 2 / (p : ℝ) + (1 - v) ^ 2) * Complex.normSq (B (i, i)) at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (i, i))]
  exact h.trans (add_le_add hOffDiv (mul_le_of_le_one_left (Complex.normSq_nonneg _) hCoeff))

/-- One-column inverse-first moment of the squared centered scalar
quadratic insertion. -/
theorem deletion_scalar_column_inverse_first (hp : 1 < p) (B : I × I → ℂ)
    (hTr : ∑ i, B (i, i) = 0) (i : I) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic B g) *
      (deletionColumnReadout g i)⁻¹) ∂law (Fin p × I)) ≤
      ENNReal.ofReal (((p : ℝ) / (p - 1)) * ∑ j : I × I, Complex.normSq (B j)) := by
  let μ := law (Fin p × I)
  let z (g : Sample (Fin p × I)) := deletionColumnReadout g i
  let f (g : Sample (Fin p × I)) := Complex.normSq (deletionScalarQuadratic B g)
  let A := ∑ j : I × I, Complex.normSq (B j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (B j)
  have hk : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans hp)
  have hCoord (j : Fin p × I) : Measurable (coordinate j : Sample (Fin p × I) → ℂ) := by
    change Measurable (fun g ↦ coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  have hz : Measurable z := by simp only [z, deletionColumnReadout, norm_coordinate_sq]; fun_prop
  have hf : Measurable f := by simp only [f, deletionScalarQuadratic, deletionRawQuadratic]; fun_prop
  have hf₀ (g : Sample (Fin p × I)) : 0 ≤ f g := Complex.normSq_nonneg _
  have hF : Integrable f μ := by
    have hMem : MemLp (deletionScalarQuadratic B : Sample (Fin p × I) → ℂ) 2 μ := by
      change MemLp (fun g ↦ deletionScalarQuadratic B g) 2 μ
      simp only [deletionScalarQuadratic, deletionRawQuadratic]
      exact memLp_finsetSum _ fun a _ ↦ (memLp_coordinate_mul_conj a.1 a.2).const_mul _
    simpa only [f, Complex.normSq_eq_norm_sq] using hMem.norm.integrable_sq
  have hPos : ∀ᵐ g ∂μ, 0 < z g := frobeniusColumn_pos (zero_lt_one.trans hp) i
  have hTilt (t : ℝ) (ht : 0 < t) :
      (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ) ≤
        ENNReal.ofReal A * ∫⁻ g, ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ := by
    let a : ℝ≥0 := ⟨t / p, div_nonneg ht.le hk.le⟩
    let u (j : Fin p × I) : ℝ≥0 := if j.2 = i then a else 0
    let mass := ∏ j, (1 + (u j : ℝ))
    let e (g : Sample (Fin p × I)) := Real.exp (-(t * z g))
    have he₀ (g : Sample (Fin p × I)) : 0 ≤ e g := Real.exp_nonneg _
    have he₁ : ∀ᵐ g ∂μ, e g ≤ 1 := by
      filter_upwards [hPos] with g hg
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hg.le))
    have heMeas : Measurable e := by unfold e; fun_prop
    have heInt : Integrable e μ := by
      refine (integrable_const (1 : ℝ)).mono' heMeas.aestronglyMeasurable ?_
      filter_upwards [he₁] with g hg
      simpa only [Real.norm_of_nonneg (he₀ g)] using hg
    have hfeInt : Integrable (fun g ↦ f g * e g) μ := by
      refine hF.mono' (hf.mul heMeas).aestronglyMeasurable ?_
      filter_upwards [he₁] with g hg
      rw [Real.norm_of_nonneg (mul_nonneg (hf₀ g) (he₀ g))]
      exact mul_le_of_le_one_right (hf₀ g) hg
    have hMassPos : 0 < mass := by unfold mass; positivity
    have hU (j : Fin p × I) : (u j : ℝ) = if j.2 = i then t / p else 0 := by
      by_cases h : j.2 = i
      · simp only [u, h, ite_true]
        rfl
      · simp [u, h]
    have hWeight (g : Sample (Fin p × I)) : deletionComplexTiltWeight u g = mass * e g := by
      rw [deletionComplexTiltWeight, Finset.prod_mul_distrib, ← Real.exp_sum]
      unfold mass e
      congr 2
      rw [Fintype.sum_prod_type]
      simp_rw [hU, neg_ite, ite_mul, neg_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      unfold z deletionColumnReadout
      rw [← Finset.mul_sum, Fintype.card_fin]
      ring
    have hMass : mass * ∫ g, e g ∂μ = 1 := by
      have h := deletion_complex_gaussian_tilt u (fun _ ↦ 1) measurable_const
      simpa only [hWeight, mul_one, integral_const_mul, integral_const, probReal_univ, one_smul] using h
    have hReal : (∫ g, f g * e g ∂μ) ≤ A * ∫ g, e g ∂μ := by
      apply (mul_le_mul_iff_right₀ hMassPos).mp
      calc
        mass * (∫ g, f g * e g ∂μ) =
            ∫ g, deletionComplexTiltWeight u g * f g ∂μ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun g ↦ by
            change mass * (f g * e g) = deletionComplexTiltWeight u g * f g
            rw [hWeight]
            ring
        _ ≤ A := scalar_rank_one_tilt_frobenius (zero_lt_one.trans hp) B hTr i a
        _ = _ := by rw [mul_left_comm mass, hMass, mul_one]
    change (∫⁻ g, ENNReal.ofReal (f g) * ENNReal.ofReal (e g) ∂μ) ≤ _
    simp_rw [← ENNReal.ofReal_mul (hf₀ _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hfeInt (ae_of_all _ fun g ↦ mul_nonneg (hf₀ g) (he₀ g)),
      ← ofReal_integral_eq_lintegral_ofReal heInt (ae_of_all _ he₀), ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hReal
  change (∫⁻ g, ENNReal.ofReal (f g * (z g)⁻¹) ∂μ) ≤ _
  simp_rw [ENNReal.ofReal_mul (hf₀ _)]
  rw [deletion_weighted_inverse_first_laplace μ z _ hz hf.ennreal_ofReal hPos]
  have hBare := deletion_weighted_inverse_first_laplace μ z (fun _ ↦ 1) hz measurable_const hPos
  simp only [one_mul] at hBare
  calc
    _ ≤ ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal A *
        ∫⁻ g, ENNReal.ofReal (Real.exp (-(t * z g))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hTilt t ht
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hBare]
      change ENNReal.ofReal A *
        (∫⁻ g : Sample (Fin p × I), ENNReal.ofReal ((deletionColumnReadout g i)⁻¹) ∂μ) = _
      rw [frobeniusColumn_inverse hp i, ← ENNReal.ofReal_mul hA, mul_comm A]

private theorem deletion_trace_inverse_lintegral_le {K : ℝ≥0∞}
    (hp : 1 < p) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1)
    (f : Sample (Fin p × I) → ℝ) (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g)
    (hColumn : ∀ i, (∫⁻ g, ENNReal.ofReal (f g * (deletionColumnReadout g i)⁻¹)
      ∂law (Fin p × I)) ≤ K) :
    (∫⁻ g, ENNReal.ofReal (f g * (deletionTraceReadout w g)⁻¹) ∂law (Fin p × I)) ≤ K := by
  let μ := law (Fin p × I)
  have hPos : ∀ᵐ g ∂μ, ∀ i, 0 < deletionColumnReadout g i := by
    rw [ae_all_iff]
    exact frobeniusColumn_pos (zero_lt_one.trans hp)
  have hMeas (i : I) :
      Measurable (fun g ↦ ENNReal.ofReal (f g * (deletionColumnReadout g i)⁻¹)) := by
    simp only [deletionColumnReadout, norm_coordinate_sq]
    fun_prop
  calc
    _ ≤ ∫⁻ g, ∑ i, ENNReal.ofReal (w i) *
        ENNReal.ofReal (f g * (deletionColumnReadout g i)⁻¹) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with g hg
      have hJ : (deletionTraceReadout w g)⁻¹ ≤ ∑ i, w i * (deletionColumnReadout g i)⁻¹ := by
        rw [deletionTraceReadout_eq_column_average]
        simpa only [show (-1 : ℤ) = -(↑(1 : ℕ)) by norm_num, zpow_neg, zpow_natCast, pow_one] using
          Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w (deletionColumnReadout g)
            (fun i _ ↦ hw i) hSum (fun i _ ↦ hg i) (-1)
      have hMul := mul_le_mul_of_nonneg_left hJ (hf₀ g)
      rw [Finset.mul_sum] at hMul
      have hWeighted (i : I) : ENNReal.ofReal (w i) *
          ENNReal.ofReal (f g * (deletionColumnReadout g i)⁻¹) =
            ENNReal.ofReal (f g * (w i * (deletionColumnReadout g i)⁻¹)) := by
        rw [← ENNReal.ofReal_mul (hw i), mul_left_comm]
      simp_rw [hWeighted]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (hf₀ g) (mul_nonneg (hw i) (inv_nonneg.mpr (hg i).le)))]
      exact ENNReal.ofReal_le_ofReal hMul
    _ ≤ ∑ i, ENNReal.ofReal (w i) * K := by
      have hWeighted (i : I) : Measurable (fun g ↦ ENNReal.ofReal (w i) *
          ENNReal.ofReal (f g * (deletionColumnReadout g i)⁻¹)) := measurable_const.mul (hMeas i)
      rw [lintegral_finsetSum _ fun i _ ↦ hWeighted i]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [lintegral_const_mul _ (hMeas i)]
      exact mul_le_mul_of_nonneg_left (hColumn i) zero_le
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hSum,
        ENNReal.ofReal_one, one_mul]

/-- The reciprocal-of-trace expectation is bounded by the one-column moment. -/
theorem deletion_trace_inverse_first (hp : 1 < p) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) :
    (∫⁻ g, ENNReal.ofReal ((deletionTraceReadout w g)⁻¹) ∂law (Fin p × I)) ≤
      ENNReal.ofReal ((p : ℝ) / (p - 1)) := by
  simpa only [one_mul] using
    deletion_trace_inverse_lintegral_le hp w hw hSum (fun _ ↦ 1) measurable_const
      (fun _ ↦ zero_le_one) (fun i ↦ by simp only [one_mul, frobeniusColumn_inverse hp i, le_refl])

/-- The first reciprocal moment of an inverse trace times the centered
quadratic second moment. -/
theorem deletion_scalar_inverse_first (hp : 1 < p) (B : I × I → ℂ)
    (hTr : ∑ i, B (i, i) = 0) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) :
    (∫⁻ g, ENNReal.ofReal (Complex.normSq (deletionScalarQuadratic B g) *
      (deletionTraceReadout w g)⁻¹) ∂law (Fin p × I)) ≤
      ENNReal.ofReal (((p : ℝ) / (p - 1)) * ∑ j : I × I, Complex.normSq (B j)) := by
  have hCoord (j : Fin p × I) : Measurable (coordinate j : Sample (Fin p × I) → ℂ) := by
    change Measurable (fun g ↦ coordinate j g)
    simp only [coordinate_apply]
    fun_prop
  refine deletion_trace_inverse_lintegral_le hp w hw hSum _ ?_
    (fun _ ↦ Complex.normSq_nonneg _) (deletion_scalar_column_inverse_first hp B hTr)
  simp only [deletionScalarQuadratic, deletionRawQuadratic]
  fun_prop

end PEPSProofs
