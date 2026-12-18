import PEPSProofs.ReadoutDeletionEightDimerDimensionRows

/-! Conditional covariance Jensen for enlargement of the internal
bond of a pure Gaussian dimer. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def dimerDimensionMatrix {a b d : ℕ} (x : EuclideanSpace ℂ (Fin a × Fin d)) :
    Matrix (Fin a × Fin b) (Fin b × Fin d) ℂ :=
  Matrix.of fun ij lk ↦ if ij.2 = lk.1 then readoutDimerScale a b d * x (ij.1, lk.2) else 0

private theorem dimerDimensionScale_norm_sq (a b d : ℕ) :
    ‖readoutDimerScale a b d‖ ^ 2 = (4 * (a : ℝ) * b * d)⁻¹ := by
  rw [readoutDimerScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]

private theorem dimerDimensionMatrix_energy {a b d : ℕ}
    (x : EuclideanSpace ℂ (Fin a × Fin d)) (y : EuclideanSpace ℂ (Fin b × Fin d)) :
    ‖(dimerDimensionMatrix (b := b) x).toEuclideanLin y‖ ^ 2 = readoutDimerDimensionEnergy x y := by
  have hEntry (i : Fin a) (j : Fin b) :
      (dimerDimensionMatrix (b := b) x).toEuclideanLin y (i, j) =
        readoutDimerScale a b d * ∑ k, x (i, k) * y (j, k) := by
    simp only [dimerDimensionMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Matrix.of_apply]
    rw [Finset.sum_eq_single j, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [hEntry, norm_mul, mul_pow, ← Finset.mul_sum, dimerDimensionScale_norm_sq]
  rw [readoutDimerDimensionEnergy, div_eq_mul_inv, mul_comm]

private theorem dimerDimensionMatrix_gram_apply {a b d : ℕ}
    (x : EuclideanSpace ℂ (Fin a × Fin d)) (p q : Fin a × Fin b) :
    (dimerDimensionMatrix (b := b) x * (dimerDimensionMatrix (b := b) x)ᴴ) p q =
      if p.2 = q.2 then (∑ k : Fin d, x (p.1, k) * conj (x (q.1, k))) /
        (4 * (a : ℂ) * b * d) else 0 := by
  let c := readoutDimerScale a b d
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, dimerDimensionMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single p.2]
  · by_cases h : p.2 = q.2
    · simp only [h, ite_true, map_mul, Complex.star_def]
      have hcc : c * conj c = ((4 * (a : ℂ) * b * d)⁻¹) := by
        dsimp only [c]
        rw [Complex.mul_conj', ← Complex.ofReal_pow, dimerDimensionScale_norm_sq]
        push_cast
        norm_num
      rw [div_eq_mul_inv, ← hcc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Ne.symm h, h]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private def dimerBondMarginal {a d : ℕ} (i : Fin (d + 1)) :
    EuclideanSpace ℂ (Fin a × Fin (d + 1)) → EuclideanSpace ℂ (Fin a × Fin d) :=
  dimerGaussianSubarray ((Function.Embedding.refl _).prodMap i.succAboveEmb)

private theorem dimerBondMarginal_measurePreserving {a d : ℕ} (i : Fin (d + 1)) :
    MeasurePreserving (dimerBondMarginal (a := a) i) (stdGaussian _) (stdGaussian _) :=
  dimerGaussianSubarray_measurePreserving _

private theorem dimerDimensionMatrix_gram_leaveBond {a b d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℂ (Fin a × Fin (d + 1))) :
    dimerDimensionMatrix (b := b) x * (dimerDimensionMatrix (b := b) x)ᴴ =
      ∑ i : Fin (d + 1), Complex.ofReal ((d + 1 : ℝ)⁻¹) •
        (dimerDimensionMatrix (b := b) (dimerBondMarginal i x) *
          (dimerDimensionMatrix (b := b) (dimerBondMarginal i x))ᴴ) := by
  ext1 p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dimerDimensionMatrix_gram_apply]
  split_ifs with h
  · let f (k : Fin (d + 1)) := x (p.1, k) * conj (x (q.1, k)) / (4 * (a : ℂ) * b)
    have hn (s c : ℂ) : s / (4 * (a : ℂ) * b * c) = (s / (4 * (a : ℂ) * b)) / c := by
      rw [div_div]
    simp only [dimerBondMarginal, dimerGaussianSubarray_apply, Function.Embedding.coe_prodMap, Prod.map_apply, Fin.coe_succAboveEmb, Function.Embedding.refl_apply, hn,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Nat.cast_add, Nat.cast_one]
    simpa only [f, ← Finset.sum_div] using dimer_leaveOne_mean hd f
  · simp

private theorem readoutDimerDimensionEnergy_slice_succ_bond {a b d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr : 1 ≤ r) (x : EuclideanSpace ℂ (Fin a × Fin (d + 1))) :
    (∫⁻ y : EuclideanSpace ℂ (Fin b × Fin (d + 1)),
      readoutInverseEnergy r (readoutDimerDimensionEnergy x y) ∂stdGaussian _) ≤
      ∑ i : Fin (d + 1), ENNReal.ofReal ((d + 1 : ℝ)⁻¹) *
        ∫⁻ y : EuclideanSpace ℂ (Fin b × Fin d),
          readoutInverseEnergy r (readoutDimerDimensionEnergy (dimerBondMarginal i x) y) ∂stdGaussian _ := by
  simpa only [dimerDimensionMatrix_energy] using
    (readoutGaussian_inverse_covariance_jensen hr (dimerDimensionMatrix (b := b) x)
      (fun i : Fin (d + 1) ↦ dimerDimensionMatrix (b := b) (dimerBondMarginal i x))
      (fun _ ↦ (d + 1 : ℝ)⁻¹) (fun _ ↦ by positivity) (dimerUniformWeight_sum d)
      (dimerDimensionMatrix_gram_leaveBond hd x))

/-- Enlarging the bond decreases the inverse moment with the
original mean-one normalization. -/
theorem readoutDimerDimensionMoment_succ_bond {d : ℕ} (hd : 0 < d) (a b : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment a b (d + 1) r ≤ readoutDimerDimensionMoment a b d r := by
  let f₁ (z : EuclideanSpace ℂ (Fin a × Fin (d + 1)) × EuclideanSpace ℂ (Fin b × Fin (d + 1))) :=
    readoutInverseEnergy r (readoutDimerDimensionEnergy z.1 z.2)
  let f₀ (z : EuclideanSpace ℂ (Fin a × Fin d) × EuclideanSpace ℂ (Fin b × Fin d)) :=
    readoutInverseEnergy r (readoutDimerDimensionEnergy z.1 z.2)
  have hf₁ : Measurable f₁ := (measurable_readoutInverseEnergy r).comp (measurable_readoutDimerDimensionEnergy a b (d + 1))
  have hf₀ : Measurable f₀ := (measurable_readoutInverseEnergy r).comp (measurable_readoutDimerDimensionEnergy a b d)
  change (∫⁻ z, f₁ z ∂(stdGaussian _).prod (stdGaussian _)) ≤ ∫⁻ z, f₀ z ∂(stdGaussian _).prod (stdGaussian _)
  rw [lintegral_prod f₁ hf₁.aemeasurable, lintegral_prod f₀ hf₀.aemeasurable]
  let f (x : EuclideanSpace ℂ (Fin a × Fin d)) := ∫⁻ y, f₀ (x, y) ∂stdGaussian _
  have hf : Measurable f := Measurable.lintegral_prod_right' hf₀
  exact (lintegral_mono (readoutDimerDimensionEnergy_slice_succ_bond hd hr)).trans_eq
    (dimer_lintegral_uniform_marginal dimerBondMarginal dimerBondMarginal_measurePreserving f hf)

theorem readoutDimerDimensionMoment_le_bond {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) (a b : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment a b D r ≤ readoutDimerDimensionMoment a b d r := by
  induction D, hD using Nat.le_induction with
  | base => exact le_rfl
  | succ D hD ih => exact (readoutDimerDimensionMoment_succ_bond (hd.trans_le hD) a b hr).trans ih

end PEPSProofs.ReadoutBorn
