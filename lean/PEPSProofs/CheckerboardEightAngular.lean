import PEPSProofs.CheckerboardNineMoments

/-! Use the same Taylor polynomial as at D = 9. Rescaling its coefficients
undoes the change of normalization from X/9 to X/8 in the partition sums. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal
open CheckerboardNine (coefficient angularQ polynomial)

abbrev Draw (a b : ℕ) := Sample (Fin a × Fin 8) × Sample (Fin b × Fin 8)

abbrev measure (a b : ℕ) : Measure (Draw a b) :=
  (law (Fin a × Fin 8)).prod (law (Fin b × Fin 8))

def angle {a b : ℕ} (z : Draw a b) : ℝ := gaussianWishartAngular z.1 z.2

def coeffEight (k : ℕ) : ℚ := coefficient k * (8 / 9) ^ k

def polyMoment (a : ℕ) : ℚ :=
  ((List.range 11).map (fun k ↦ coeffEight k * angularQ 8 a 16 k)).sum

theorem rescale (x : ℝ) :
    polynomial x = ∑ k ∈ Finset.range 11, (coeffEight k : ℝ) * (x / 8) ^ k := by
  rw [CheckerboardNine.polynomial_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coeffEight, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat,
    mul_assoc, ← mul_pow]
  rw [show 8 / 9 * (x / 8) = x / 9 by ring]

theorem angle_moment {a : ℕ} (ha : 8 ≤ a) (k : ℕ) :
    Integrable (fun z ↦ (angle z / 8) ^ k) (measure a 16) ∧
      (∫ z, (angle z / 8) ^ k ∂measure a 16) = (angularQ 8 a 16 k : ℝ) := by
  let f (z : Draw a 16) := (angle z / 8) ^ k
  have hf : Measurable f := (measurable_gaussianWishartAngular.div_const _).pow_const _
  have hn : 0 ≤ᵐ[measure a 16] f :=
    (gaussianWishartAngular_ae_pos (I := Fin 8) (by omega : 0 < a) (by decide : 0 < 16)).mono
      fun _ h ↦ pow_nonneg (div_nonneg h.le (by norm_num)) _
  have he : (∫⁻ z, ENNReal.ofReal (f z) ∂measure a 16) = ENNReal.ofReal (angularQ 8 a 16 k : ℝ) := by
    simpa only [Nat.cast_ofNat, f, angle] using
      CheckerboardNine.angular_lintegral (by decide : 0 < 8) ha (by decide : 8 ≤ 16) k
  have hi : HasFiniteIntegral f (measure a 16) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hn.mono fun _ h ↦ Real.enorm_eq_ofReal h), he]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable, he,
    ENNReal.toReal_ofReal (CheckerboardNine.angular_nonneg _ _ _ _)]

theorem poly_integral {a : ℕ} (ha : 8 ≤ a) :
    Integrable (fun z ↦ polynomial (angle z)) (measure a 16) ∧
      (∫ z, polynomial (angle z) ∂measure a 16) = (polyMoment a : ℝ) := by
  have hi (k : ℕ) (_ : k ∈ Finset.range 11) :
      Integrable (fun z ↦ (coeffEight k : ℝ) * (angle z / 8) ^ k) (measure a 16) :=
    (angle_moment ha k).1.const_mul _
  simp_rw [rescale]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, polyMoment, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (angle_moment ha k).2]
  simp only [Function.comp_apply, Rat.cast_mul]

end PEPSProofs.ReadoutBorn.CheckerboardEight
