import PEPSProofs.ReadoutDeletionEightAngularRegularity
import PEPSProofs.ReadoutDeletionEightDimerRemainder
import Mathlib.Data.Rat.BigOperators

/-! The executable degree-20 centered-moment table is the actual
centered integral of the six-dimensional Wishart angle. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private abbrev DimerSample (a b : ℕ) := Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6)

private abbrev dimerLaw (a b : ℕ) : Measure (DimerSample a b) :=
  (law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))

theorem dimerAngle_positive_integral {a b : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) (k : ℕ) :
    Integrable (fun z : DimerSample a b ↦ (gaussianWishartAngular z.1 z.2 / 6) ^ k) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (gaussianWishartAngular z.1 z.2 / 6) ^ k ∂dimerLaw a b) =
        (angularMoment a b k : ℝ) := by
  let f (z : DimerSample a b) := (gaussianWishartAngular z.1 z.2 / 6) ^ k
  have hf : Measurable f := (measurable_gaussianWishartAngular.div_const _).pow_const _
  have hNN : 0 ≤ᵐ[dimerLaw a b] f := (gaussianWishartAngular_ae_pos (I := Fin 6)
    (by omega : 0 < a) (by omega : 0 < b)).mono fun _ hp ↦ pow_nonneg (div_nonneg hp.le (by positivity)) _
  have hMom := angularMoment_eq_lintegral ha hb k
  have hFinite : HasFiniteIntegral f (dimerLaw a b) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun x hx ↦ Real.enorm_eq_ofReal hx)]
    exact hMom.symm ▸ ENNReal.ofReal_lt_top
  have hNum : 0 ≤ (angularMoment a b k : ℝ) := by
    unfold angularMoment
    simp only [Rat.cast_div, Rat.cast_natCast]
    positivity
  refine ⟨⟨hf.aestronglyMeasurable, hFinite⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hf.aestronglyMeasurable, hMom, ENNReal.toReal_ofReal hNum]

private theorem dimer_centered_expand (x : ℝ) (m : ℕ) :
    (1 - x) ^ m =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (-6 : ℝ) ^ j * (x / 6) ^ j := by
  rw [show 1 - x = (-6 : ℝ) * (x / 6) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_pow, one_pow, mul_one]
  ring

private theorem dimer_moment_array_get {a b j : ℕ} (hj : j < 21) :
    ((List.range 21).map (angularMoment a b)).toArray[j]! = angularMoment a b j := by
  rw [getElem!_pos _ _ (by simpa using hj)]
  simp

/-- Every center power is integrable, and through order 20 its integral
equals the rational binomial transform in the dimer certificate. -/
theorem centralMoment_eq_integral {a b m : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) (hm : m ≤ 20) :
    Integrable (fun z : DimerSample a b ↦ (1 - gaussianWishartAngular z.1 z.2) ^ m) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (1 - gaussianWishartAngular z.1 z.2) ^ m ∂dimerLaw a b) =
      (centralMoment m (((List.range 21).map (angularMoment a b)).toArray) : ℝ) := by
  let f (j : ℕ) (z : DimerSample a b) :=
    (Nat.choose m j : ℝ) * (-6 : ℝ) ^ j * (gaussianWishartAngular z.1 z.2 / 6) ^ j
  have hInt (j : ℕ) : Integrable (f j) (dimerLaw a b) :=
    (dimerAngle_positive_integral ha hb j).1.const_mul _
  have hEq (j : ℕ) : (∫ z, f j z ∂dimerLaw a b) =
      (Nat.choose m j : ℝ) * (-6 : ℝ) ^ j * angularMoment a b j := by
    unfold f
    rw [integral_const_mul, (dimerAngle_positive_integral ha hb j).2]
  simp_rw [dimer_centered_expand]
  change Integrable (fun z ↦ ∑ j ∈ Finset.range (m + 1), f j z) (dimerLaw a b) ∧ _
  refine ⟨integrable_finsetSum _ fun j _ ↦ hInt j, ?_⟩
  change (∫ z, ∑ j ∈ Finset.range (m + 1), f j z ∂dimerLaw a b) = _
  rw [integral_finsetSum _ (fun j _ ↦ hInt j)]
  simp_rw [hEq]
  unfold centralMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < 21 := by have := Finset.mem_range.mp hj; omega
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, dimer_moment_array_get hj']

/-- The degree-nine inverse-power polynomial is integrable and its
integral is the corresponding rational polynomial in the table. -/
theorem dimerTaylor_eq_integral {a b : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) (t : ℕ) :
    Integrable (fun z : DimerSample a b ↦ readoutDimerTaylor t (gaussianWishartAngular z.1 z.2)) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, readoutDimerTaylor t (gaussianWishartAngular z.1 z.2) ∂dimerLaw a b) =
        (((List.range 10).map fun j ↦ (Nat.choose (t + j - 1) j : ℚ) *
          centralMoment j (((List.range 21).map (angularMoment a b)).toArray)).sum : ℝ) := by
  have hJ (j : ℕ) (hj : j ∈ Finset.range 10) : j ≤ 20 := by
    have := Finset.mem_range.mp hj
    omega
  have hInt (j : ℕ) (hj : j ∈ Finset.range 10) :
      Integrable (fun z : DimerSample a b ↦ (Nat.choose (t + j - 1) j : ℝ) *
        (1 - gaussianWishartAngular z.1 z.2) ^ j) (dimerLaw a b) :=
    (centralMoment_eq_integral ha hb (hJ j hj)).1.const_mul _
  unfold readoutDimerTaylor
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, (centralMoment_eq_integral ha hb (hJ j hj)).2]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]

end PEPSProofs.ReadoutBorn.EightDimerCertificate
