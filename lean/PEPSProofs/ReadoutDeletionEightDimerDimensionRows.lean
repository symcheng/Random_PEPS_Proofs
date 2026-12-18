import PEPSProofs.ReadoutDeletionEightDimerDimensionBasic

/-! Convex ordering as the number of independent physical rows of
either Gaussian array increases. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem dimerUniformWeight_sum (n : ℕ) :
    (∑ _ : Fin (n + 1), (n + 1 : ℝ)⁻¹) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity : (0 : ℝ) < n + 1).ne'

/-- Averaging tests of standard-law marginals preserves the test integral. -/
theorem dimer_lintegral_uniform_marginal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {n : ℕ} (e : Fin (n + 1) → X → Y)
    (he : ∀ i, MeasurePreserving (e i) μ ν) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, ∑ i, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * f (e i z) ∂μ) = ∫⁻ z, f z ∂ν := by
  let w := ENNReal.ofReal ((n + 1 : ℝ)⁻¹)
  have hm (i : Fin (n + 1)) : Measurable (fun z ↦ f (e i z)) := hf.comp (he i).measurable
  change (∫⁻ z, ∑ i, w * f (e i z) ∂μ) = _
  rw [lintegral_finsetSum (f := fun i z ↦ w * f (e i z)) Finset.univ
    (fun i _ ↦ measurable_const.mul (hm i))]
  simp_rw [lintegral_const_mul _ (hm _), (he _).lintegral_comp hf, ← Finset.sum_mul]
  change (∑ _ : Fin (n + 1), ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) * _ = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), dimerUniformWeight_sum, ENNReal.ofReal_one, one_mul]

private theorem readoutDimerDimensionEnergy_leaveRow {a b d : ℕ} (ha : 0 < a)
    (x : EuclideanSpace ℂ (Fin (a + 1) × Fin d)) (y : EuclideanSpace ℂ (Fin b × Fin d)) :
    readoutDimerDimensionEnergy x y = ∑ i : Fin (a + 1), (a + 1 : ℝ)⁻¹ *
      readoutDimerDimensionEnergy (dimerGaussianSubarray (i.succAboveEmb.prodMap (Function.Embedding.refl _)) x) y := by
  let f (i : Fin (a + 1)) :=
    (∑ j : Fin b, ‖∑ k : Fin d, x (i, k) * y (j, k)‖ ^ 2) / (4 * (b : ℝ) * d)
  have hnorm (c t : ℝ) : t / (4 * c * b * d) = (t / (4 * (b : ℝ) * d)) / c := by
    rw [div_div]
    congr 1
    ring
  have hLarge : readoutDimerDimensionEnergy x y = (∑ i, f i) / (a + 1 : ℝ) := by
    simp only [readoutDimerDimensionEnergy, hnorm, Nat.cast_add, Nat.cast_one, f, Finset.sum_div]
  have hSmall (i : Fin (a + 1)) :
      readoutDimerDimensionEnergy (dimerGaussianSubarray (i.succAboveEmb.prodMap (Function.Embedding.refl _)) x) y =
        (∑ k : Fin a, f (i.succAbove k)) / a := by
    simp only [readoutDimerDimensionEnergy, dimerGaussianSubarray_apply, Function.Embedding.coe_prodMap, Prod.map_apply, Fin.coe_succAboveEmb, Function.Embedding.refl_apply,
      hnorm, f, Finset.sum_div]
  simp_rw [hLarge, hSmall]
  exact dimer_leaveOne_mean ha f

/-- Increasing the left physical dimension decreases the inverse
moment, with its mean-one normalization. -/
theorem readoutDimerDimensionMoment_succ_left {a : ℕ} (ha : 0 < a) (b d : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment (a + 1) b d r ≤ readoutDimerDimensionMoment a b d r := by
  let e (i : Fin (a + 1)) (z : EuclideanSpace ℂ (Fin (a + 1) × Fin d) × EuclideanSpace ℂ (Fin b × Fin d)) :=
    (dimerGaussianSubarray (i.succAboveEmb.prodMap (Function.Embedding.refl (Fin d))) z.1, z.2)
  let f (z : EuclideanSpace ℂ (Fin a × Fin d) × EuclideanSpace ℂ (Fin b × Fin d)) :=
    readoutInverseEnergy r (readoutDimerDimensionEnergy z.1 z.2)
  have hf : Measurable f := (measurable_readoutInverseEnergy r).comp (measurable_readoutDimerDimensionEnergy a b d)
  have he (i : Fin (a + 1)) :
      MeasurePreserving (e i) ((stdGaussian _).prod (stdGaussian _)) ((stdGaussian _).prod (stdGaussian _)) :=
    (dimerGaussianSubarray_measurePreserving (i.succAboveEmb.prodMap (Function.Embedding.refl (Fin d)))).prod
      (MeasurePreserving.id _)
  refine le_of_le_of_eq (lintegral_mono fun z ↦ ?_) (dimer_lintegral_uniform_marginal e he f hf)
  rw [readoutDimerDimensionEnergy_leaveRow ha]
  exact readoutInverseEnergy_finset_jensen hr _ _ (fun _ ↦ by positivity) (dimerUniformWeight_sum a)
    (fun i ↦ readoutDimerDimensionEnergy_nonneg _ _)

theorem readoutDimerDimensionMoment_le_left {a A : ℕ} (ha : 0 < a) (hA : a ≤ A) (b d : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment A b d r ≤ readoutDimerDimensionMoment a b d r := by
  induction A, hA using Nat.le_induction with
  | base => exact le_rfl
  | succ A hA ih => exact (readoutDimerDimensionMoment_succ_left (ha.trans_le hA) b d hr).trans ih

theorem readoutDimerDimensionMoment_le_right {b B : ℕ} (hb : 0 < b) (hB : b ≤ B) (a d : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    readoutDimerDimensionMoment a B d r ≤ readoutDimerDimensionMoment a b d r := by
  rw [readoutDimerDimensionMoment_swap a B, readoutDimerDimensionMoment_swap a b]
  exact readoutDimerDimensionMoment_le_left hb hB a d hr

end PEPSProofs.ReadoutBorn
