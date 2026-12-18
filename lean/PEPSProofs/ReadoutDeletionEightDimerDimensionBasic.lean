import PEPSProofs.ReadoutDeletionEightDimerPure

/-! Finite Gaussian marginalization and the normalization of the
pure-exterior dimer energy. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def dimerCoordinateProjection {I J : Type*} (e : I ↪ J) [DecidableEq J] : Matrix I J ℂ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

/-- Restrict a standard Gaussian to any collection of distinct
coordinates. The chosen coordinates retain their joint standard law. -/
def dimerGaussianSubarray {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (x : EuclideanSpace ℂ J) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i ↦ x (e i)

@[simp] theorem dimerGaussianSubarray_apply {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (x : EuclideanSpace ℂ J) (i : I) : dimerGaussianSubarray e x i = x (e i) := rfl

theorem dimerGaussianSubarray_measurePreserving {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ↪ J) :
    MeasurePreserving (dimerGaussianSubarray e) (stdGaussian _) (stdGaussian _) := by
  let M := dimerCoordinateProjection e
  have hM : M * Mᴴ = 1 := by
    ext1 i j
    simp only [Matrix.mul_apply, M, dimerCoordinateProjection, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases h : i = j
      · subst j
        simp
      · simp [Matrix.one_apply_ne h, Ne.symm (e.injective.ne h)]
    · intro b hb hn
      simp [Ne.symm hn]
    · simp
  have h : (M.toEuclideanLin : EuclideanSpace ℂ J → EuclideanSpace ℂ I) = dimerGaussianSubarray e := by
    funext x
    ext1 i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      M, dimerCoordinateProjection, Matrix.of_apply, dimerGaussianSubarray, PiLp.toLp_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro b hb hn
      simp [Ne.symm hn]
    · simp
  rw [← h]
  exact seedCoisometry_measurePreserving M hM

/-- A mean over all indices equals the average of its leave-one-out
means. This also applies entrywise to complex Gaussian covariances. -/
theorem dimer_leaveOne_mean {n : ℕ} (hn : 0 < n) {R : Type*} [Field R] [CharZero R]
    (f : Fin (n + 1) → R) :
    (∑ k, f k) / (n + 1 : R) =
      ∑ i : Fin (n + 1), (n + 1 : R)⁻¹ * ((∑ k : Fin n, f (i.succAbove k)) / n) := by
  have hs (i : Fin (n + 1)) : (∑ k : Fin n, f (i.succAbove k)) = (∑ k, f k) - f i := by
    exact eq_sub_of_add_eq' (Fin.sum_univ_succAbove f i).symm
  have hn₀ : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn₁ : (n + 1 : R) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  simp_rw [hs, sub_div, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, ← Finset.sum_div]
  field_simp
  ring

/-- Unit-mean pure dimer energy on two complex standard Gaussian
arrays. The factor four converts the real Gaussian normalization. -/
def readoutDimerDimensionEnergy {a b d : ℕ}
    (x : EuclideanSpace ℂ (Fin a × Fin d)) (y : EuclideanSpace ℂ (Fin b × Fin d)) : ℝ :=
  (∑ i : Fin a, ∑ j : Fin b, ‖∑ k : Fin d, x (i, k) * y (j, k)‖ ^ 2) /
    (4 * (a : ℝ) * b * d)

theorem readoutDimerDimensionEnergy_nonneg {a b d : ℕ}
    (x : EuclideanSpace ℂ (Fin a × Fin d)) (y : EuclideanSpace ℂ (Fin b × Fin d)) :
    0 ≤ readoutDimerDimensionEnergy x y := by
  unfold readoutDimerDimensionEnergy
  positivity

theorem measurable_readoutDimerDimensionEnergy (a b d : ℕ) :
    Measurable (fun z : EuclideanSpace ℂ (Fin a × Fin d) × EuclideanSpace ℂ (Fin b × Fin d) ↦
      readoutDimerDimensionEnergy z.1 z.2) := by
  unfold readoutDimerDimensionEnergy
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (Measurable.norm (Finset.measurable_fun_sum _ fun k _ ↦ ?_)).pow_const _
  fun_prop

/-- The inverse power on the pure dimer with fixed physical and
virtual dimensions. -/
def readoutDimerDimensionMoment (a b d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : EuclideanSpace ℂ (Fin a × Fin d) × EuclideanSpace ℂ (Fin b × Fin d),
    readoutInverseEnergy r (readoutDimerDimensionEnergy z.1 z.2) ∂(stdGaussian _).prod (stdGaussian _)

theorem readoutDimerDimensionMoment_swap (a b d : ℕ) (r : ℝ) :
    readoutDimerDimensionMoment a b d r = readoutDimerDimensionMoment b a d r := by
  unfold readoutDimerDimensionMoment
  rw [← lintegral_prod_swap]
  apply lintegral_congr
  intro z
  congr 1
  change readoutDimerDimensionEnergy z.2 z.1 = readoutDimerDimensionEnergy z.1 z.2
  unfold readoutDimerDimensionEnergy
  rw [Finset.sum_comm]
  simp only [mul_comm (z.1 _), show (4 : ℝ) * a * b * d = 4 * b * a * d by ring]

/-- A normalized pure exterior contributes exactly the scalar
dimension energy. -/
theorem readoutDimerPure_norm_dimensionEnergy {a b d : ℕ}
    {R : Type*} [Fintype R] (ψ : EuclideanSpace ℂ R) (hψ : ‖ψ‖ = 1)
    (x : EuclideanSpace ℂ (Fin a × Fin d)) (y : EuclideanSpace ℂ (Fin b × Fin d)) :
    ‖readoutDimerPureVector ψ.ofLp (readoutDimerScale a b d) x y‖ ^ 2 =
      readoutDimerDimensionEnergy x y := by
  let c := readoutDimerScale a b d
  have hc : ‖c‖ ^ 2 = (4 * (a : ℝ) * b * d)⁻¹ := by
    unfold c
    rw [readoutDimerScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  have hEntry (i : Fin a) (j : Fin b) (r : R) :
      readoutDimerPureVector ψ.ofLp c x y (i, j, r) = (ψ r * c) * ∑ k, x (i, k) * y (j, k) := by
    simp only [readoutDimerPureVector, PiLp.toLp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hψ' : ∑ r, ‖ψ r‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  change ‖readoutDimerPureVector ψ.ofLp c x y‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hEntry, norm_mul, mul_pow, ← Finset.sum_mul, hψ', one_mul]
  simp_rw [← Finset.mul_sum, hc]
  rw [readoutDimerDimensionEnergy, div_eq_mul_inv, mul_comm]

/-- Exact identification with the circular Gaussian Frobenius moment
used by the finite numerical tariff. -/
theorem readoutDimerDimensionMoment_eq_frobenius {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    {r : ℝ} (hr : 0 ≤ r) :
    readoutDimerDimensionMoment a b d r =
      ∫⁻ z : QICLean.ComplexGaussian.Sample (Fin a × Fin d) × QICLean.ComplexGaussian.Sample (Fin b × Fin d),
        ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-r))
        ∂(QICLean.ComplexGaussian.law _).prod (QICLean.ComplexGaussian.law _) := by
  let ψ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have h := readoutDimerPureMoment_eq_Frobenius ha hb hd hr ψ hψ
  simp_rw [readoutDimerPure_norm_dimensionEnergy ψ hψ] at h
  exact h

end PEPSProofs.ReadoutBorn
