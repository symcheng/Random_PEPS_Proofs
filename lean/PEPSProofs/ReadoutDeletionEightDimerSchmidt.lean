import PEPSProofs.ReadoutDeletionEightDimerCovariance
import PEPSProofs.ReadoutSeedSchmidtGram

/-! Conditional Schmidt comparison for the inverse powers of a
Gaussian contraction. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem measurable_readoutSchmidtGaussian {P I J : Type*}
    [MeasurableSpace P] [Fintype I] [Fintype J] [DecidableEq J]
    (r : ℝ) (M : P → Matrix I J ℂ) (hM : ∀ i j, Measurable (fun x ↦ M x i j)) :
    Measurable (fun x : P × EuclideanSpace ℂ J ↦ readoutInverseEnergy r (‖(M x.1).toEuclideanLin x.2‖ ^ 2)) := by
  apply (measurable_readoutInverseEnergy r).comp
  simp only [EuclideanSpace.norm_sq_eq]
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.pow_const ?_ 2
  apply Measurable.norm
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ ((hM i j).comp measurable_fst).mul
    ((show Measurable fun g : EuclideanSpace ℂ J ↦ g j by fun_prop).comp measurable_snd)

set_option maxHeartbeats 600000 in
/-- The conditional inverse moment with an entangled unit exterior
is bounded by a uniform bound for all pure Schmidt slices. -/
theorem readoutSchmidt_gaussian_integral_bound
    {P I U E R : Type*} [MeasurableSpace P] [Fintype I] [Fintype U] [Fintype E] [Fintype R]
    [DecidableEq I] [DecidableEq U] [DecidableEq E]
    {r : ℝ} (hr : 1 ≤ r) (μ : Measure P)
    (ψ : EuclideanSpace ℂ (E × R)) (hψ : ‖ψ‖ = 1)
    (T : P → I → U → R → ℂ) (hT : ∀ i u v, Measurable (fun p ↦ T p i u v))
    (bound : ℝ≥0∞)
    (hSlice : ∀ φ : EuclideanSpace ℂ R, ‖φ‖ = 1 →
      (∫⁻ x : P × EuclideanSpace ℂ U,
        readoutInverseEnergy r (‖(seedSchmidtSlice φ.ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
          ∂μ.prod (stdGaussian (EuclideanSpace ℂ U))) ≤ bound) :
    (∫⁻ x : P × EuclideanSpace ℂ (E × U),
      readoutInverseEnergy r (‖(seedSchmidtContraction ψ.ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
        ∂μ.prod (stdGaussian (EuclideanSpace ℂ (E × U)))) ≤ bound := by
  classical
  obtain ⟨w, L, R₀, hw, hWeight, hL, hR, hEq⟩ :=
    QICLean.ComplexGaussian.exists_probability_schmidtSourceFrames ψ hψ
  let φ a : EuclideanSpace ℂ R := WithLp.toLp 2 fun j ↦ R₀ j a
  have hφ a : ‖φ a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hDiag := congrFun (congrFun hR a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hDiag
    rw [← Complex.ofReal_inj]
    push_cast
    convert hDiag using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow]
    exact_mod_cast congrArg Complex.ofReal (Complex.sq_norm (R₀ j a)) |>.trans
      (Complex.normSq_eq_conj_mul_self (z := R₀ j a))
  let F (x : P × EuclideanSpace ℂ (E × U)) :=
    readoutInverseEnergy r (‖(seedSchmidtContraction ψ.ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
  let S a (x : P × EuclideanSpace ℂ U) :=
    readoutInverseEnergy r (‖(seedSchmidtSlice (φ a).ofLp (T x.1)).toEuclideanLin x.2‖ ^ 2)
  let γE := stdGaussian (EuclideanSpace ℂ (E × U))
  let γU := stdGaussian (EuclideanSpace ℂ U)
  have hF : Measurable F := by
    refine measurable_readoutSchmidtGaussian r (fun p ↦ seedSchmidtContraction ψ.ofLp (T p)) ?_
    intro i j
    simp only [seedSchmidtContraction, Matrix.of_apply]
    exact Finset.measurable_sum _ fun v _ ↦ measurable_const.mul (hT i j.2 v)
  have hS a : Measurable (S a) := by
    refine measurable_readoutSchmidtGaussian r (fun p ↦ seedSchmidtSlice (φ a).ofLp (T p)) ?_
    intro i j
    simp only [seedSchmidtSlice, Matrix.of_apply]
    exact Finset.measurable_sum _ fun v _ ↦ measurable_const.mul (hT i j v)
  have hPt (p : P) :
      (∫⁻ x, F (p, x) ∂γE) ≤ ∑ a, ENNReal.ofReal (w a) * ∫⁻ x, S a (p, x) ∂γU := by
    change (∫⁻ x, readoutInverseEnergy r
      (‖(seedSchmidtContraction ψ.ofLp (T p)).toEuclideanLin x‖ ^ 2) ∂γE) ≤
        ∑ a, ENNReal.ofReal (w a) * ∫⁻ x, readoutInverseEnergy r
          (‖(seedSchmidtSlice (φ a).ofLp (T p)).toEuclideanLin x‖ ^ 2) ∂γU
    apply readoutGaussian_inverse_covariance_jensen hr _ _ w hw hWeight
    refine seedSchmidt_contraction_gram ψ.ofLp (T p) w L R₀ hw hL fun e v ↦ ?_
    exact (congrFun hEq (e, v)).symm
  have hInner a : Measurable (fun p ↦ ∫⁻ x, S a (p, x) ∂γU) := (hS a).lintegral_prod_right'
  change (∫⁻ x, F x ∂μ.prod γE) ≤ bound
  calc
    _ = ∫⁻ p, ∫⁻ x, F (p, x) ∂γE ∂μ := lintegral_prod _ hF.aemeasurable
    _ ≤ ∫⁻ p, ∑ a, ENNReal.ofReal (w a) * ∫⁻ x, S a (p, x) ∂γU ∂μ := lintegral_mono hPt
    _ = ∑ a, ENNReal.ofReal (w a) * ∫⁻ x, S a x ∂μ.prod γU := by
      rw [lintegral_finsetSum
        (f := fun a p ↦ ENNReal.ofReal (w a) * ∫⁻ x, S a (p, x) ∂γU)
        Finset.univ (fun a _ ↦ measurable_const.mul (hInner a))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [lintegral_const_mul (f := fun p ↦ ∫⁻ x, S a (p, x) ∂γU) _ (hInner a),
        lintegral_prod (S a) (hS a).aemeasurable]
    _ ≤ ∑ a, ENNReal.ofReal (w a) * bound := by
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul' le_rfl (hSlice (φ a) (hφ a))
    _ = bound := by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hWeight,
      ENNReal.ofReal_one, one_mul]

end PEPSProofs.ReadoutBorn
