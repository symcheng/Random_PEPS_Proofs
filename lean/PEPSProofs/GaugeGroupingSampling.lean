import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Proposal-independent variance lower bounds for the real grouped weights. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace PEPSProofs.GaugeGrouping

variable {I : Type*} [Fintype I]

/-- The conditional variance of a single full-support finite importance sample. -/
noncomputable def importanceVariance (w q : I → ℝ) : ℝ :=
  ∑ i, q i * (w i / q i - ∑ j, w j) ^ 2

theorem importanceVariance_eq_secondMoment (w q : I → ℝ)
    (hq : ∀ i, 0 < q i) (hnormal : ∑ i, q i = 1) :
    importanceVariance w q = (∑ i, w i ^ 2 / q i) - (∑ i, w i) ^ 2 := by
  let Z := ∑ i, w i
  have he (i : I) : q i * (w i / q i - Z) ^ 2 =
      w i ^ 2 / q i - 2 * Z * w i + Z ^ 2 * q i := by
    field_simp [(hq i).ne']
    ring
  unfold importanceVariance
  change (∑ i, q i * (w i / q i - Z) ^ 2) = (∑ i, w i ^ 2 / q i) - Z ^ 2
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hnormal, mul_one]
  change (∑ i, w i ^ 2 / q i) - (2 * Z * Z) + Z ^ 2 = _
  ring

theorem importanceVariance_ge_absoluteSum (w q : I → ℝ)
    (hq : ∀ i, 0 < q i) (hnormal : ∑ i, q i = 1) :
    (∑ i, |w i|) ^ 2 - (∑ i, w i) ^ 2 ≤ importanceVariance w q := by
  rw [importanceVariance_eq_secondMoment w q hq hnormal]
  apply sub_le_sub_right
  have hsum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i ↦ |w i|)
    (f := q) (g := fun i ↦ w i ^ 2 / q i) Finset.univ
    (fun i _ ↦ (hq i).le) (fun i _ ↦ div_nonneg (sq_nonneg _) (hq i).le) fun i _ ↦ by
      have he : q i * (w i ^ 2 / q i) = w i ^ 2 := by field_simp [(hq i).ne']
      rw [sq_abs, he]
  simpa [hnormal] using hsum

/-- The variance bound holds for every proposal once the simultaneous sign bound holds. -/
theorem importanceVariance_ge_of_sign_bound (w q : I → ℝ)
    (hq : ∀ i, 0 < q i) (hnormal : ∑ i, q i = 1) {s : ℝ} (hs : 0 < s)
    (hZ : 0 ≤ ∑ i, w i) (hsign : ∑ i, w i ≤ s * ∑ i, |w i|) :
    (∑ i, w i) ^ 2 * (s⁻¹ ^ 2 - 1) ≤ importanceVariance w q := by
  let Z := ∑ i, w i
  let A := ∑ i, |w i|
  have hZA : Z / s ≤ A := (div_le_iff₀ hs).mpr (by simpa [Z, A, mul_comm] using hsign)
  have hsq := pow_le_pow_left₀ (div_nonneg hZ hs.le) hZA 2
  calc
    Z ^ 2 * (s⁻¹ ^ 2 - 1) = (Z / s) ^ 2 - Z ^ 2 := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ A ^ 2 - Z ^ 2 := sub_le_sub_right hsq _
    _ ≤ importanceVariance w q := importanceVariance_ge_absoluteSum w q hq hnormal

/-- If centered square-integrable samples are uncorrelated, their per-step variance
lower bound divides only by the number of samples. -/
theorem variance_sampleMean_ge_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Fin M → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (horth : ∀ i j, i ≠ j → cov[X i, X j; μ] = 0) {v : ℝ} (hvar : ∀ i, v ≤ Var[X i; μ]) :
    v / M ≤ Var[fun ω ↦ (M : ℝ)⁻¹ * ∑ i, X i ω; μ] := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [variance_const_mul, variance_fun_sum hX]
  have hcov (i : Fin M) : (∑ j, cov[X i, X j; μ]) = Var[X i; μ] := by
    rw [Finset.sum_eq_single i, covariance_self (hX i).aemeasurable]
    · intro j _ hj
      exact horth i j hj.symm
    · simp
  simp_rw [hcov]
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) ↦ hvar i)
  have htotal' : (M : ℝ) * v ≤ ∑ i, Var[X i; μ] := by simpa using htotal
  calc
    v / M = ((M : ℝ)⁻¹) ^ 2 * ((M : ℝ) * v) := by
      field_simp [hM'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal' (sq_nonneg _)

private theorem covariance_eq_zero_of_condExp_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXm : AEStronglyMeasurable[m] X μ) (hYcond : μ[Y | m] =ᵐ[μ] 0) :
    cov[X, Y; μ] = 0 := by
  have hYint : Integrable Y μ := hY.integrable (by norm_num)
  have hYmean : μ[Y] = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hYcond]
    simp
  have hXY : μ[X * Y | m] =ᵐ[μ] (0 : Ω → ℝ) :=
    (condExp_mul_of_aestronglyMeasurable_left hXm (hX.integrable_mul hY) hYint).trans
      (by filter_upwards [hYcond] with x hx; simp [hx])
  rw [covariance_eq_sub hX hY, hYmean, mul_zero, sub_zero, ← integral_condExp hm,
    integral_congr_ae hXY]
  simp

/-- Adaptive centered samples with zero conditional means and per-step conditional second-moment
bound obey the same variance lower bound as independently chosen samples. -/
theorem variance_sampleMean_ge_of_conditional {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Fin M → Ω → ℝ) (past : Fin M → MeasurableSpace Ω) (hle : ∀ i, past i ≤ mΩ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hXm : ∀ i j, i < j → AEStronglyMeasurable[past j] (X i) μ)
    (hmean : ∀ i, μ[X i | past i] =ᵐ[μ] 0)
    {v : ℝ} (hsecond : ∀ i, ∀ᵐ ω ∂μ, v ≤ (μ[(fun x ↦ X i x ^ 2) | past i]) ω) :
    v / M ≤ Var[fun ω ↦ (M : ℝ)⁻¹ * ∑ i, X i ω; μ] := by
  refine variance_sampleMean_ge_of_uncorrelated hM X hX (fun i j hij ↦ ?_) fun i ↦ ?_
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact covariance_eq_zero_of_condExp_zero (hle j) (hX i) (hX j) (hXm i j hlt) (hmean j)
    · rw [covariance_comm]
      exact covariance_eq_zero_of_condExp_zero (hle i) (hX j) (hX i) (hXm j i hgt) (hmean i)
  · have hXmean : μ[X i] = 0 := by
      rw [← integral_condExp (hle i), integral_congr_ae (hmean i)]
      simp
    rw [variance_eq_integral (hX i).aemeasurable, hXmean]
    simp only [sub_zero]
    rw [← integral_condExp (hle i)]
    have hge := integral_mono_ae (integrable_const v) integrable_condExp (hsecond i)
    simpa using hge

end PEPSProofs.GaugeGrouping
