import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower tail of the number of good tubes in the proof of
`thm:signedlocalproducts` (SM, `app:signedlocalproducts`). -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {M : ℕ}

/-- The number of good tubes, viewed as a real random variable. -/
noncomputable def goodTubeCount (good : Fin M → Set Ω) : Ω → ℝ :=
  ∑ i, (good i).indicator (fun _ ↦ (1 : ℝ))

/-- Pairwise independence suffices for the lower tail in the manuscript.
The individual probabilities may differ. Their common lower bound gives
a lower bound on the mean, while the variance is at most the actual mean. -/
theorem goodTubeCount_lower_tail [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {good : Fin M → Set Ω} {p t : ℝ} (hmeas : ∀ i, MeasurableSet (good i))
    (hindep : Pairwise fun i j ↦ IndepSet (good i) (good j) μ)
    (hp : ∀ i, p ≤ μ.real (good i)) (hpos : 0 < (M : ℝ) * p)
    (ht : t ≤ (M : ℝ) * p / 2) :
    μ.real {ω | goodTubeCount good ω < t} ≤ 4 / ((M : ℝ) * p) := by
  let X := fun i ↦ (good i).indicator (fun _ ↦ (1 : ℝ))
  have hX (i : Fin M) : MemLp (X i) 2 μ :=
    (memLp_const (1 : ℝ)).indicator (hmeas i).nullMeasurableSet
  have hsum : MemLp (goodTubeCount good) 2 μ :=
    memLp_finsetSum' _ fun i _ ↦ hX i
  let m := ∫ ω, goodTubeCount good ω ∂μ
  have hmean : m = ∑ i, ∫ ω, X i ω ∂μ := by
    simp only [m, goodTubeCount, Finset.sum_apply]
    exact integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two
  have hlower : (M : ℝ) * p ≤ m := by
    rw [hmean]
    calc
      _ = ∑ _ : Fin M, p := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        rw [show (∫ ω, X i ω ∂μ) = μ.real (good i) from integral_indicator_one (hmeas i)]
        exact hp i
  have hvar : variance (goodTubeCount good) μ ≤ m := by
    have hpair : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := by
      intro i j hij
      exact indep_of_indep_of_le (hindep hij)
        (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton (good i) (1 : ℝ))
        (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton (good j) (1 : ℝ))
    change variance (∑ i, X i) μ ≤ m
    rw [IndepFun.variance_sum (fun i _ ↦ hX i) (fun _ _ _ _ hij ↦ hpair hij), hmean]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : X i ^ 2 = X i := by
      ext ω
      by_cases h : ω ∈ good i <;> simp [X, h]
    simpa only [hsq] using variance_le_expectation_sq (hX i).aestronglyMeasurable
  have hm : 0 < m := hpos.trans_le hlower
  have hsub : {ω | goodTubeCount good ω < t} ⊆
      {ω | m / 2 ≤ |goodTubeCount good ω - m|} := by
    intro ω hω
    change goodTubeCount good ω < t at hω
    refine le_trans ?_ (neg_le_abs (goodTubeCount good ω - m))
    linarith only [ht, hlower, hω]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hsum (half_pos hm)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ m / (m / 2) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 4 / m := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hpos hlower

end PEPSProofs.SignedLocalProduct
