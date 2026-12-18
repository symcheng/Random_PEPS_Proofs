import PEPSProofs.SignedLocalProductGrowth
import PEPSProofs.SignedLocalProductTail

/-! The exceptional event in `thm:signedlocalproducts`. The numerical
exponent here comes from the Gaussian small-ball bound in the paper. -/

namespace PEPSProofs.SignedLocalProduct

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology

/-- Probability lower bound for one candidate, before the comparison
with the negative eighth power of the volume. -/
noncomputable def tubeProbability (C : ℝ) (r t : ℕ) : ℝ :=
  Real.exp (-(C * (2 * (r : ℝ) + 6)) * Real.log (((2 * (r : ℝ) + 6) + 1) * ((t : ℝ) + 1)))

/-- Fewer than the target number of tubes is a measurable event, whose
probability tends to zero under the stated independent small-ball bounds. -/
theorem too_few_tubes {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (r L : ℕ → ℕ)
    {C : ℝ} (hC : 1 ≤ C) (hL : Tendsto L atTop atTop)
    (hr : (fun i ↦ (r i : ℝ)) =o[atTop]
      (fun i ↦ Real.log (L i ^ 2 : ℕ) / Real.log (Real.log (L i ^ 2 : ℕ))))
    (good : ∀ i, Fin (tubePacking (r i) (L i)) → Set (Ω i))
    (hmeas : ∀ᶠ i in atTop, ∀ j, MeasurableSet (good i j))
    (hindep : ∀ᶠ i in atTop, Pairwise fun j k ↦ IndepSet (good i j) (good i k) (μ i))
    (hprob : ∀ᶠ i in atTop, ∀ j,
      tubeProbability C (r i) (tubeCount C (r i) (L i ^ 2)) ≤ (μ i).real (good i j)) :
    let B := fun i ↦ {ω | goodTubeCount (good i) ω < (tubeCount C (r i) (L i ^ 2) : ℝ)}
    (∀ᶠ i in atTop, MeasurableSet (B i)) ∧
      Tendsto (fun i ↦ (μ i).real (B i)) atTop (𝓝 0) := by
  intro B
  constructor
  · filter_upwards [hmeas] with i hi
    refine measurableSet_lt ?_ measurable_const
    change Measurable (fun ω ↦ goodTubeCount (good i) ω)
    simp only [goodTubeCount, Finset.sum_apply]
    apply Finset.measurable_fun_sum
    exact fun j _ ↦ measurable_const.indicator (hi j)
  · obtain ⟨hmean, hhalf⟩ := tubePacking_growth r L hC hL hr
    have hp := tube_probability_lower r (fun i ↦ L i ^ 2) hC
      (hL.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)) hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hmean (a := (4 : ℝ))) (Eventually.of_forall fun _ ↦
        measureReal_nonneg) ?_
    filter_upwards [hmeas, hindep, hprob, hp, hmean.eventually_gt_atTop 0, hhalf]
      with i hm hi hpr hpi hpos ht
    exact goodTubeCount_lower_tail hm hi (fun j ↦ hpi.trans (hpr j)) hpos ht

end PEPSProofs.SignedLocalProduct
