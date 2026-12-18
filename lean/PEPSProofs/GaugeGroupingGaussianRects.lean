import PEPSProofs.GaugeGroupingGaussianDisk
import PEPSProofs.GaugeGroupingProbability
import Mathlib.Analysis.Complex.Basic

/-! The entrywise good events under a product law of disjoint rectangles. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

/-- Independent Gaussian coordinates for the entries of a rectangle. -/
noncomputable def rectanglePairLaw (I : Type*) [Fintype I] : Measure (I → ℝ × ℝ) :=
  Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (rectanglePairLaw I) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I ↦
    (gaussianReal 0 1).prod (gaussianReal 0 1)))

/-- Every entry of the rectangle lies in a disk around its reference value. -/
def gaussianGoodRectangle {I : Type*} (reference : I → ℂ) (u : ℝ) : Set (I → ℝ × ℝ) :=
  Set.pi univ fun i ↦ {x | ‖pairComplex x / (√2 : ℝ) - reference i‖ ≤ u}

private theorem measurable_entryDisk (a : ℂ) (u : ℝ) :
    MeasurableSet {x : ℝ × ℝ | ‖pairComplex x / (√2 : ℝ) - a‖ ≤ u} := by
  have hp : Continuous pairComplex := Complex.equivRealProdCLM.symm.continuous
  exact measurableSet_le ((hp.div_const _).sub continuous_const).norm.measurable measurable_const

theorem measurable_gaussianGoodRectangle {I : Type*} [Finite I] (reference : I → ℂ) (u : ℝ) :
    MeasurableSet (gaussianGoodRectangle reference u) :=
  MeasurableSet.pi (toFinite _).countable fun i _ ↦ measurable_entryDisk (reference i) u

theorem gaussianGoodRectangle_mass {I : Type*} [Fintype I] (reference : I → ℂ) (u : ℝ)
    (ha : ∀ i, ‖reference i‖ ≤ 1) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    ENNReal.ofReal ((u ^ 2 / 100) ^ Fintype.card I) ≤
      rectanglePairLaw I (gaussianGoodRectangle reference u) := by
  rw [rectanglePairLaw, gaussianGoodRectangle, Measure.pi_pi, ENNReal.ofReal_pow (by positivity)]
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ ↦ gaussianPair_disk_mass (reference i) (ha i) hu hu₁

def gaussianGoodRectangleEvent {I J : Type*} (reference : J → I → ℂ) (u : ℝ) (j : J) :
    Set (J → I → ℝ × ℝ) :=
  (fun x ↦ x j) ⁻¹' gaussianGoodRectangle (reference j) u

private theorem iIndepFun_rectangleEvents {I J : Type*} [Fintype I] [Fintype J]
    (reference : J → I → ℂ) (u : ℝ) :
    iIndepFun (fun j ↦ goodIndicator (gaussianGoodRectangleEvent reference u j))
      (Measure.pi fun _ : J ↦ rectanglePairLaw I) := by
  have hindep := iIndepFun_pi (μ := fun _ : J ↦ rectanglePairLaw I)
    (X := fun j ↦ goodIndicator (gaussianGoodRectangle (reference j) u)) fun j ↦
      (measurable_const.indicator (measurable_gaussianGoodRectangle (reference j) u)).aemeasurable
  convert hindep using 1
  funext j x
  classical
  by_cases h : x j ∈ gaussianGoodRectangle (reference j) u <;>
    simp [goodIndicator, gaussianGoodRectangleEvent, h]

private theorem rectangleEvent_mass {I J : Type*} [Fintype I] [Fintype J]
    (reference : J → I → ℂ) (u : ℝ) (j : J) (ha : ∀ i, ‖reference j i‖ ≤ 1)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    (u ^ 2 / 100) ^ Fintype.card I ≤
      (Measure.pi fun _ : J ↦ rectanglePairLaw I).real (gaussianGoodRectangleEvent reference u j) := by
  have h := (measurePreserving_eval (fun _ : J ↦ rectanglePairLaw I) j).measure_preimage
    (measurable_gaussianGoodRectangle (reference j) u).nullMeasurableSet
  rw [Measure.real, gaussianGoodRectangleEvent, h]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (gaussianGoodRectangle_mass (reference j) u ha hu hu₁)

/-- The manuscript's exponential lower tail under the product law of disjoint rectangles. -/
theorem gaussianGoodRectangles_lower_tail {I J : Type*} [Fintype I] [Fintype J]
    (reference : J → I → ℂ) (u : ℝ) (ha : ∀ j i, ‖reference j i‖ ≤ 1)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    (Measure.pi fun _ : J ↦ rectanglePairLaw I).real
      {x | (∑ j, goodIndicator (gaussianGoodRectangleEvent reference u j) x) ≤
        (u ^ 2 / 100) ^ Fintype.card I * Fintype.card J / 2} ≤
      Real.exp (-((u ^ 2 / 100) ^ Fintype.card I * Fintype.card J) / 8) :=
  measure_goodCount_le_exp (gaussianGoodRectangleEvent reference u)
    (fun j ↦ (measurable_gaussianGoodRectangle (reference j) u).preimage (measurable_pi_apply j))
    (iIndepFun_rectangleEvents reference u) (pow_nonneg (div_nonneg (sq_nonneg u) (by norm_num)) _)
    (fun j ↦ rectangleEvent_mass reference u j (ha j) hu hu₁)

end PEPSProofs.GaugeGrouping
