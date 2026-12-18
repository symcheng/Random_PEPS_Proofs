import PEPSProofs.CheckerboardNinePartitions
import PEPSProofs.CheckerboardNineDimerRemainder
import PEPSProofs.ReadoutDeletionEightAngularRegularity

/-! Compute the degree-ten polynomial directly in the raw moments of X/9.
Each partition sum occurs only once. The change of basis is an exact
polynomial identity over the reals. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def coefficient : ℕ → ℚ
  | 0 => 15715
  | 1 => -1396332
  | 2 => 56064960
  | 3 => -1337219280
  | 4 => 20962690245
  | 5 => -225569541960
  | 6 => 1686806488584
  | 7 => -8654112789840
  | 8 => 29148871891545
  | 9 => -58198305857580
  | 10 => 52301766015000
  | _ => 0

def polyMoment (a b : ℕ) : ℚ :=
  ((List.range 11).map (fun k ↦ coefficient k * angularQ 9 a b k)).sum

theorem polynomial_eq (x : ℝ) :
    polynomial x = ∑ k ∈ Finset.range 11, (coefficient k : ℝ) * (x / 9) ^ k := by
  norm_num [polynomial, readoutDimerTaylor, Finset.sum_range_succ, Nat.choose, coefficient]
  ring

abbrev Draw (a b : ℕ) := Sample (Fin a × Fin 9) × Sample (Fin b × Fin 9)

abbrev measure (a b : ℕ) : Measure (Draw a b) :=
  (law (Fin a × Fin 9)).prod (law (Fin b × Fin 9))

def angle {a b : ℕ} (z : Draw a b) : ℝ := gaussianWishartAngular z.1 z.2

theorem angular_integral {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) (k : ℕ) :
    Integrable (fun z ↦ (angle z / 9) ^ k) (measure a b) ∧
      (∫ z, (angle z / 9) ^ k ∂measure a b) = (angularQ 9 a b k : ℝ) := by
  let f (z : Draw a b) := (angle z / 9) ^ k
  have hf : Measurable f := (measurable_gaussianWishartAngular.div_const _).pow_const _
  have hn : 0 ≤ᵐ[measure a b] f :=
    (gaussianWishartAngular_ae_pos (I := Fin 9) (by omega : 0 < a) (by omega : 0 < b)).mono
      fun _ h ↦ pow_nonneg (div_nonneg h.le (by norm_num)) _
  have he : (∫⁻ z, ENNReal.ofReal (f z) ∂measure a b) = ENNReal.ofReal (angularQ 9 a b k : ℝ) := by
    simpa only [Nat.cast_ofNat, f, angle] using angular_lintegral (by decide : 0 < 9) ha hb k
  have hi : HasFiniteIntegral f (measure a b) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hn.mono fun _ h ↦ Real.enorm_eq_ofReal h), he]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable, he,
    ENNReal.toReal_ofReal (angular_nonneg _ _ _ _)]

theorem polynomial_integral {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) :
    Integrable (fun z ↦ polynomial (angle z)) (measure a b) ∧
      (∫ z, polynomial (angle z) ∂measure a b) = (polyMoment a b : ℝ) := by
  have hi (k : ℕ) (_ : k ∈ Finset.range 11) :
      Integrable (fun z ↦ (coefficient k : ℝ) * (angle z / 9) ^ k) (measure a b) :=
    (angular_integral ha hb k).1.const_mul _
  simp_rw [polynomial_eq]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, polyMoment, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (angular_integral ha hb k).2]
  simp only [Function.comp_apply, Rat.cast_mul]

end PEPSProofs.ReadoutBorn.CheckerboardNine
