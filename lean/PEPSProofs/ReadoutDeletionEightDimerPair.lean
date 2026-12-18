import PEPSProofs.ReadoutDeletionEightDimerSchmidt

/-! Eliminate the two exterior leg groups of an adjacent Gaussian
dimer by conditioning and Schmidt decomposition. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {E F I J K R : Type*} [Fintype E] [Fintype F] [Fintype I] [Fintype J] [Fintype K] [Fintype R]
  [DecidableEq E] [DecidableEq F] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq R]

/-- The bilinear Gaussian vector with the bond contracted and the
external unit vector retained. -/
def readoutDimerVector (ψ : E × (F × R) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (E × (I × K))) (y : EuclideanSpace ℂ (F × (J × K))) :
    EuclideanSpace ℂ (I × (J × R)) :=
  WithLp.toLp 2 fun o ↦ ∑ e, ∑ f, ∑ k, ψ (e, f, o.2.2) * c * x (e, o.1, k) * y (f, o.2.1, k)

/-- The same vector after the first exterior group has been removed. -/
def readoutDimerRightVector (ψ : F × R → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (F × (J × K))) :
    EuclideanSpace ℂ (I × (J × R)) :=
  WithLp.toLp 2 fun o ↦ ∑ f, ∑ k, ψ (f, o.2.2) * c * x (o.1, k) * y (f, o.2.1, k)

/-- The pure-exterior Gaussian dimer vector. -/
def readoutDimerPureVector (ψ : R → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (J × K)) :
    EuclideanSpace ℂ (I × (J × R)) :=
  WithLp.toLp 2 fun o ↦ ∑ k, ψ o.2.2 * c * x (o.1, k) * y (o.2.1, k)

private def dimerLeftCoefficients (c : ℂ) (y : EuclideanSpace ℂ (F × (J × K)))
    (o : I × (J × R)) (ik : I × K) (fr : F × R) : ℂ :=
  if ik.1 = o.1 ∧ fr.2 = o.2.2 then c * y (fr.1, o.2.1, ik.2) else 0

private def dimerRightCoefficients (c : ℂ) (x : EuclideanSpace ℂ (I × K))
    (o : I × (J × R)) (jk : J × K) (r : R) : ℂ :=
  if jk.1 = o.2.1 ∧ r = o.2.2 then c * x (o.1, jk.2) else 0

omit [Fintype J] [DecidableEq F] [DecidableEq J] in
private theorem readoutDimer_left_expand (ψ : E × (F × R) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (E × (I × K))) (y : EuclideanSpace ℂ (F × (J × K))) :
    (seedSchmidtContraction ψ (dimerLeftCoefficients c y)).toEuclideanLin x =
      readoutDimerVector ψ c x y := by
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    seedSchmidtContraction, Matrix.of_apply, readoutDimerVector, PiLp.toLp_apply]
  simp only [Fintype.sum_prod_type, dimerLeftCoefficients, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single o.1]
  · simp only [true_and, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · intro i _ hi
    simp [hi]
  · simp

omit [Fintype J] [DecidableEq F] [DecidableEq J] in
private theorem readoutDimer_left_slice (ψ : F × R → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (F × (J × K))) :
    (seedSchmidtSlice ψ (dimerLeftCoefficients c y)).toEuclideanLin x =
      readoutDimerRightVector ψ c x y := by
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    seedSchmidtSlice, Matrix.of_apply, readoutDimerRightVector, PiLp.toLp_apply]
  simp only [Fintype.sum_prod_type, dimerLeftCoefficients, Finset.sum_mul]
  rw [Finset.sum_eq_single o.1]
  · simp only [true_and, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · intro i _ hi
    simp [hi]
  · simp

omit [Fintype I] [DecidableEq I] in
private theorem readoutDimer_right_expand (ψ : F × R → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (F × (J × K))) :
    (seedSchmidtContraction ψ (dimerRightCoefficients c x)).toEuclideanLin y =
      readoutDimerRightVector ψ c x y := by
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    seedSchmidtContraction, Matrix.of_apply, readoutDimerRightVector, PiLp.toLp_apply]
  simp only [Fintype.sum_prod_type, dimerRightCoefficients, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_eq_single o.2.1]
  · simp only [true_and, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype I] [DecidableEq I] in
private theorem readoutDimer_right_slice (ψ : R → ℂ) (c : ℂ)
    (x : EuclideanSpace ℂ (I × K)) (y : EuclideanSpace ℂ (J × K)) :
    (seedSchmidtSlice ψ (dimerRightCoefficients c x)).toEuclideanLin y =
      readoutDimerPureVector ψ c x y := by
  ext o
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    seedSchmidtSlice, Matrix.of_apply, readoutDimerPureVector, PiLp.toLp_apply]
  simp only [Fintype.sum_prod_type, dimerRightCoefficients, Finset.sum_mul]
  rw [Finset.sum_eq_single o.2.1]
  · simp only [true_and, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype F] [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    [DecidableEq F] [DecidableEq J] [DecidableEq K] in
private theorem measurable_dimerLeftCoefficients (c : ℂ) (o : I × (J × R)) (ik : I × K) (fr : F × R) :
    Measurable (fun y ↦ dimerLeftCoefficients c y o ik fr) := by
  unfold dimerLeftCoefficients
  split <;> fun_prop

omit [Fintype I] [Fintype J] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] in
private theorem measurable_dimerRightCoefficients (c : ℂ) (o : I × (J × R)) (jk : J × K) (r : R) :
    Measurable (fun x ↦ dimerRightCoefficients c x o jk r) := by
  unfold dimerRightCoefficients
  split <;> fun_prop

/-- Both exterior groups may be removed for a uniform inverse-moment
bound on the resulting pure Gaussian dimer. -/
theorem readoutDimerMoment_le_pure {r : ℝ} (hr : 1 ≤ r)
    (ψ : EuclideanSpace ℂ (E × (F × R))) (hψ : ‖ψ‖ = 1) (c : ℂ) (bound : ℝ≥0∞)
    (hPure : ∀ φ : EuclideanSpace ℂ R, ‖φ‖ = 1 →
      (∫⁻ z : EuclideanSpace ℂ (I × K) × EuclideanSpace ℂ (J × K),
        readoutInverseEnergy r (‖readoutDimerPureVector φ.ofLp c z.1 z.2‖ ^ 2)
        ∂(stdGaussian _).prod (stdGaussian _)) ≤ bound) :
    (∫⁻ z : EuclideanSpace ℂ (F × (J × K)) × EuclideanSpace ℂ (E × (I × K)),
      readoutInverseEnergy r (‖readoutDimerVector ψ.ofLp c z.2 z.1‖ ^ 2)
      ∂(stdGaussian _).prod (stdGaussian _)) ≤ bound := by
  simp_rw [← readoutDimer_left_expand]
  apply readoutSchmidt_gaussian_integral_bound hr _ ψ hψ (dimerLeftCoefficients c)
    (measurable_dimerLeftCoefficients c) bound
  intro φ hφ
  simp_rw [readoutDimer_left_slice]
  rw [← lintegral_prod_swap]
  simp_rw [← readoutDimer_right_expand]
  apply readoutSchmidt_gaussian_integral_bound hr _ φ hφ (dimerRightCoefficients c)
    (measurable_dimerRightCoefficients c) bound
  intro ξ hξ
  simp_rw [readoutDimer_right_slice]
  exact hPure ξ hξ

end PEPSProofs.ReadoutBorn
