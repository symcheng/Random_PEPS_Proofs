import PEPSProofs.ReadoutSeedSchmidtIntegral

/-! A three-site conditional contraction before eliminating any external
register. Its coefficients include the two internal bonds and the physical
row restrictions. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E F H I J K R O : Type*}
  [Fintype E] [Fintype F] [Fintype H] [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype O]

def seedTripleVector (ψ : E × (F × (H × R)) → ℂ)
    (C : O → I × (J × K) → R → ℂ)
    (x : EuclideanSpace ℂ (E × I)) (y : EuclideanSpace ℂ (F × J))
    (z : EuclideanSpace ℂ (H × K)) : EuclideanSpace ℂ O :=
  WithLp.toLp 2 fun o ↦
    ∑ a : E × I, ∑ b : F × J, ∑ c : H × K, ∑ r : R,
      ψ (a.1, b.1, c.1, r) * C o (a.2, b.2, c.2) r * x a * y b * z c

def seedTripleFirstCoefficients (C : O → I × (J × K) → R → ℂ)
    (y : EuclideanSpace ℂ (F × J)) (z : EuclideanSpace ℂ (H × K))
    (o : O) (i : I) (v : F × (H × R)) : ℂ :=
  ∑ j : J, ∑ k : K, C o (i, j, k) v.2.2 * y (v.1, j) * z (v.2.1, k)

omit [Fintype F] [Fintype H] [Fintype I] [Fintype R] [Fintype O] in
private theorem seedTripleFirstCoefficients_measurable (C : O → I × (J × K) → R → ℂ)
    (o : O) (i : I) (v : F × (H × R)) :
    Measurable (fun p : EuclideanSpace ℂ (F × J) × EuclideanSpace ℂ (H × K) ↦
      seedTripleFirstCoefficients C p.1 p.2 o i v) := by
  simp only [seedTripleFirstCoefficients]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  fun_prop

omit [Fintype O] in
private theorem seedTripleFirst_expand [DecidableEq E] [DecidableEq I]
    (ψ : E × (F × (H × R)) → ℂ) (C : O → I × (J × K) → R → ℂ)
    (x : EuclideanSpace ℂ (E × I)) (y : EuclideanSpace ℂ (F × J))
    (z : EuclideanSpace ℂ (H × K)) :
    (seedSchmidtContraction ψ (seedTripleFirstCoefficients C y z)).toEuclideanLin x =
      seedTripleVector ψ C x y z := by
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, seedSchmidtContraction,
    Matrix.of_apply, seedTripleFirstCoefficients, seedTripleVector, PiLp.toLp_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

omit [Fintype O] in
theorem seedTripleVector_cycle
    (ψ : E × (F × (H × R)) → ℂ) (C : O → I × (J × K) → R → ℂ)
    (x : EuclideanSpace ℂ (E × I)) (y : EuclideanSpace ℂ (F × J))
    (z : EuclideanSpace ℂ (H × K)) :
    seedTripleVector ψ C x y z =
      seedTripleVector (fun a : F × (H × (E × R)) ↦ ψ (a.2.2.1, a.1, a.2.1, a.2.2.2))
        (fun o (a : J × (K × I)) r ↦ C o (a.2.2, a.1, a.2.1) r) y z x := by
  ext o
  simp only [seedTripleVector, PiLp.toLp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

private def seedPaddingIndex (I : Type*) : I ≃ PUnit.{1} × I where
  toFun i := (PUnit.unit, i)
  invFun i := i.2
  left_inv _ := rfl
  right_inv i := by cases i.1; rfl

def seedPadding {I : Type*} [Fintype I] : EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ (PUnit.{1} × I) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (seedPaddingIndex I)

theorem seedPadding_apply {I : Type*} [Fintype I] (x : EuclideanSpace ℂ I) (p : PUnit.{1} × I) :
    seedPadding x p = x p.2 := by
  simp only [seedPadding, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    seedPaddingIndex]
  rfl

theorem seedPadding_measurePreserving {I : Type*} [Fintype I] :
    MeasurePreserving (seedPadding (I := I)) (stdGaussian (EuclideanSpace ℂ I))
      (stdGaussian (EuclideanSpace ℂ (PUnit.{1} × I))) :=
  ⟨seedPadding.continuous.measurable, stdGaussian_map (seedPadding (I := I))⟩

def seedTripleMoment (ψ : EuclideanSpace ℂ (E × (F × (H × R))))
    (C : O → I × (J × K) → R → ℂ) : ℝ≥0∞ :=
  ∫⁻ w : (EuclideanSpace ℂ (F × J) × EuclideanSpace ℂ (H × K)) × EuclideanSpace ℂ (E × I),
    seedInverseFourth (‖seedTripleVector ψ.ofLp C w.2 w.1.1 w.1.2‖ ^ 2)
    ∂((stdGaussian (EuclideanSpace ℂ (F × J))).prod (stdGaussian (EuclideanSpace ℂ (H × K)))).prod
      (stdGaussian (EuclideanSpace ℂ (E × I)))

theorem seedTripleMoment_integrand_measurable
    (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) (C : O → I × (J × K) → R → ℂ) :
    Measurable (fun w : (EuclideanSpace ℂ (F × J) × EuclideanSpace ℂ (H × K)) × EuclideanSpace ℂ (E × I) ↦
      seedInverseFourth (‖seedTripleVector ψ.ofLp C w.2 w.1.1 w.1.2‖ ^ 2)) := by
  apply seedInverseFourth_measurable.comp
  simp only [EuclideanSpace.norm_sq_eq]
  refine Finset.measurable_sum _ fun o _ ↦ Measurable.pow_const (Measurable.norm ?_) 2
  simp only [seedTripleVector, PiLp.toLp_apply]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  fun_prop

omit [Fintype O] in
private theorem seedTripleFirstSlice_expand [DecidableEq I]
    (φ : EuclideanSpace ℂ (F × (H × R))) (C : O → I × (J × K) → R → ℂ)
    (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ (F × J)) (z : EuclideanSpace ℂ (H × K)) :
    (seedSchmidtSlice φ.ofLp (seedTripleFirstCoefficients C y z)).toEuclideanLin x =
      seedTripleVector (seedPadding φ).ofLp C (seedPadding x) y z := by
  rw [← seedTripleFirst_expand]
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, seedSchmidtContraction,
    seedSchmidtSlice, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

/-- The extended inverse fourth moment of a three-site contraction cannot
increase when bounded by the worst unit source on the other two sites.
The first Gaussian register is genuinely integrated out through Schmidt
comparison, including singular covariances. -/
theorem seedTripleMoment_first_bound [DecidableEq E] [DecidableEq I] [DecidableEq O]
    (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) (hψ : ‖ψ‖ = 1)
    (C : O → I × (J × K) → R → ℂ) (A : ℝ≥0∞)
    (hA : ∀ φ : EuclideanSpace ℂ (F × (H × R)), ‖φ‖ = 1 →
      seedTripleMoment (seedPadding φ) C ≤ A) :
    seedTripleMoment ψ C ≤ A := by
  let μ := (stdGaussian (EuclideanSpace ℂ (F × J))).prod (stdGaussian (EuclideanSpace ℂ (H × K)))
  obtain ⟨w, Y, hw, hsum, hY, h⟩ := seedSchmidt_split_product μ ψ hψ
    (fun p ↦ seedTripleFirstCoefficients C p.1 p.2)
    (fun o i v ↦ seedTripleFirstCoefficients_measurable C o i v)
  simp_rw [seedTripleFirst_expand] at h
  calc
    seedTripleMoment ψ C ≤ ∑ a, ENNReal.ofReal (w a) *
        seedTripleMoment (seedPadding (WithLp.toLp 2 fun r ↦ Y r a)) C := by
      refine h.trans_eq ?_
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (ENNReal.ofReal (w a) * ·) ?_
      let φ : EuclideanSpace ℂ (F × (H × R)) := WithLp.toLp 2 fun r ↦ Y r a
      let f := fun p : (EuclideanSpace ℂ (F × J) × EuclideanSpace ℂ (H × K)) ×
          EuclideanSpace ℂ (PUnit.{1} × I) ↦
        seedInverseFourth (‖seedTripleVector (seedPadding φ).ofLp C p.2 p.1.1 p.1.2‖ ^ 2)
      change (∫⁻ x, seedInverseFourth (‖(seedSchmidtSlice φ.ofLp
        (seedTripleFirstCoefficients C x.1.1 x.1.2)).toEuclideanLin x.2‖ ^ 2)
          ∂μ.prod (stdGaussian (EuclideanSpace ℂ I))) = _
      simp_rw [seedTripleFirstSlice_expand φ C]
      change (∫⁻ x, f (x.1, seedPadding x.2) ∂μ.prod (stdGaussian (EuclideanSpace ℂ I))) =
        ∫⁻ x, f x ∂μ.prod (stdGaussian (EuclideanSpace ℂ (PUnit.{1} × I)))
      exact ((MeasurePreserving.id μ).prod seedPadding_measurePreserving).lintegral_comp
        (seedTripleMoment_integrand_measurable (seedPadding φ) C)
    _ ≤ ∑ a, ENNReal.ofReal (w a) * A := Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hA _ (hY a)) zero_le
    _ = A := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one, one_mul]

def seedCycleBoundary (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) :
    EuclideanSpace ℂ (F × (H × (E × R))) :=
  WithLp.toLp 2 fun a ↦ ψ (a.2.2.1, a.1, a.2.1, a.2.2.2)

theorem seedCycleBoundary_norm (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) :
    ‖seedCycleBoundary ψ‖ = ‖ψ‖ := by
  let e : (F × (H × (E × R))) ≃ (E × (F × (H × R))) :=
    { toFun := fun a ↦ (a.2.2.1, a.1, a.2.1, a.2.2.2)
      invFun := fun a ↦ (a.2.1, a.2.2.1, a.1, a.2.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, seedCycleBoundary]
  exact e.sum_comp (fun a ↦ ‖ψ a‖ ^ 2)

def seedCycleCoefficient (C : O → I × (J × K) → R → ℂ) :
    O → J × (K × I) → R → ℂ :=
  fun o a r ↦ C o (a.2.2, a.1, a.2.1) r

theorem seedTripleMoment_cycle (ψ : EuclideanSpace ℂ (E × (F × (H × R))))
    (C : O → I × (J × K) → R → ℂ) :
    seedTripleMoment ψ C = seedTripleMoment (seedCycleBoundary ψ) (seedCycleCoefficient C) := by
  let μ := stdGaussian (EuclideanSpace ℂ (E × I))
  let ν := stdGaussian (EuclideanSpace ℂ (F × J))
  let ξ := stdGaussian (EuclideanSpace ℂ (H × K))
  have hm : MeasurePreserving (fun w : (EuclideanSpace ℂ (F × J) × EuclideanSpace ℂ (H × K)) ×
      EuclideanSpace ℂ (E × I) ↦ ((w.1.2, w.2), w.1.1))
      ((ν.prod ξ).prod μ) ((ξ.prod μ).prod ν) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc ν ξ μ)
  rw [seedTripleMoment, seedTripleMoment]
  rw [← hm.lintegral_comp (seedTripleMoment_integrand_measurable (seedCycleBoundary ψ) (seedCycleCoefficient C))]
  refine lintegral_congr fun w ↦ ?_
  rw [seedTripleVector_cycle ψ.ofLp C]
  rfl

/-- Apply conditional Gaussian Schmidt comparison to each of the three
exterior registers. The surviving auxiliary unit vector lives only on
the exterior row register. -/
theorem seedTripleMoment_three_sites_bound [DecidableEq E] [DecidableEq F] [DecidableEq H]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq O]
    (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) (hψ : ‖ψ‖ = 1)
    (C : O → I × (J × K) → R → ℂ) (A : ℝ≥0∞)
    (hA : ∀ φ : EuclideanSpace ℂ (PUnit.{1} × (PUnit.{1} × (PUnit.{1} × R))), ‖φ‖ = 1 →
      seedTripleMoment φ C ≤ A) :
    seedTripleMoment ψ C ≤ A := by
  apply seedTripleMoment_first_bound ψ hψ C A
  intro φ hφ
  rw [seedTripleMoment_cycle]
  apply seedTripleMoment_first_bound _ (by rwa [seedCycleBoundary_norm, LinearIsometryEquiv.norm_map]) _ A
  intro χ hχ
  rw [seedTripleMoment_cycle]
  apply seedTripleMoment_first_bound _ (by rwa [seedCycleBoundary_norm, LinearIsometryEquiv.norm_map]) _ A
  intro η hη
  rw [seedTripleMoment_cycle]
  change seedTripleMoment (seedCycleBoundary (seedPadding η)) C ≤ A
  exact hA _ (by rwa [seedCycleBoundary_norm, LinearIsometryEquiv.norm_map])

end PEPSProofs.ReadoutBorn
