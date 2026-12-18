import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Interpolation of the area, turn and Markov row counts in
`bias:eq:contourcriterion`, with the weights from `bias:prop:partialsix`. -/

namespace PEPSProofs.BiasConstant

/-- A common bound on the three sums also bounds their pointwise geometric
interpolation summed over the same finite family of shapes. -/
theorem interpolate_sum {ι : Type*} [Fintype ι] (a b c : ι → ℝ) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (ha' : (∑ i, a i) ≤ M) (hb' : (∑ i, b i) ≤ M) (hc' : (∑ i, c i) ≤ M) :
    (∑ i, a i ^ (0.671 : ℝ) * b i ^ (0.095 : ℝ) * c i ^ (0.234 : ℝ)) ≤ M := by
  calc
    _ ≤ ∑ i, (0.671 * a i + 0.095 * b i + 0.234 * c i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num)
        (by norm_num) (ha i) (hb i) (hc i) (by norm_num)
    _ ≤ M := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [ha', hb', hc']

end PEPSProofs.BiasConstant
