import PEPSProofs.GaugeGroupingPairedWeights
import PEPSProofs.GaugeGroupingSampling
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Conditional relative mean-square error of adaptive sampling from the grouped torus weights. -/

open TNLean.PEPS MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace PEPSProofs.GaugeGrouping

private theorem pmf_real_mass_sum {I : Type*} [Fintype I] (q : PMF I) :
    ∑ a, (q a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a)]
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

private theorem lintegral_importance_shift_sq {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (q : PMF I) (w : I → ℝ) (hq : ∀ j, 0 < (q j).toReal) (a : ℝ) :
    (∫⁻ j, ENNReal.ofReal ((a + (w j / (q j).toReal - ∑ k, w k)) ^ 2) ∂q.toMeasure) =
      ENNReal.ofReal (a ^ 2 + importanceVariance w (fun j ↦ (q j).toReal)) := by
  let m := fun j ↦ (q j).toReal
  let Z := ∑ j, w j
  have hmass : ∑ j, m j = 1 := pmf_real_mass_sum q
  have hcenter (j : I) : m j * (w j / m j - Z) = w j - Z * m j := by
    field_simp [m, (hq j).ne']
  rw [← ofReal_integral_eq_lintegral_ofReal (.of_finite) (Eventually.of_forall fun j ↦ sq_nonneg _),
    PMF.integral_eq_sum]
  congr 1
  change (∑ j, m j * (a + (w j / m j - Z)) ^ 2) = a ^ 2 + ∑ j, m j * (w j / m j - Z) ^ 2
  have hexpand (j : I) : m j * (a + (w j / m j - Z)) ^ 2 =
      a ^ 2 * m j + 2 * a * (m j * (w j / m j - Z)) + m j * (w j / m j - Z) ^ 2 := by ring
  simp_rw [hexpand, hcenter, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
  change a ^ 2 * 1 + 2 * a * (Z - Z * 1) + _ = _
  simp

section Conditional

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem lintegral_of_adaptive_steps (M : ℕ) (X : ℕ → Ω → ℝ) (Z v : ℝ) (hv : 0 ≤ v)
    (past : ℕ → MeasurableSpace Ω) (hle : ∀ i < M, past i ≤ mΩ)
    (hX : ∀ i < M, Measurable (X i))
    (hknown : ∀ j i, j < i → i < M → Measurable[past i] (X j))
    (hstep : ∀ i < M, ∀ᵐ ω ∂μ, ∀ a : ℝ, ENNReal.ofReal (a ^ 2 + v) ≤
      ∫⁻ y, ENNReal.ofReal ((a + (X i y - Z)) ^ 2) ∂condExpKernel μ (past i) ω) :
    ENNReal.ofReal (M * v) ≤ ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ Finset.range M, (X i ω - Z)) ^ 2) ∂μ := by
  let S (i : ℕ) (ω : Ω) := ∑ j ∈ Finset.range i, (X j ω - Z)
  let Q (i : ℕ) (ω : Ω) := ENNReal.ofReal ((S i ω) ^ 2)
  have hsucc : ∀ i < M, (∫⁻ ω, Q i ω ∂μ) + ENNReal.ofReal v ≤ ∫⁻ ω, Q (i + 1) ω ∂μ := by
    intro i hi
    have hS : Measurable[past i] (S i) := Finset.measurable_sum _ fun j hj ↦
      (hknown j i (Finset.mem_range.mp hj) hi).sub measurable_const
    have hQ : Measurable[past i] (Q i) := (hS.pow_const 2).ennreal_ofReal
    let f : Ω × Ω → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((S i y.1 + (X i y.2 - Z)) ^ 2)
    have hf : Measurable[(past i).prod mΩ] f :=
      (((hS.comp measurable_fst).add (((hX i hi).comp measurable_snd).sub measurable_const)).pow_const 2).ennreal_ofReal
    have hfdiag : @Measurable Ω (Ω × Ω) mΩ ((past i).prod mΩ) Function.diag :=
      (measurable_id'' (hle i hi)).prodMk measurable_id
    have hinner : Measurable[past i] (fun ω ↦ ∫⁻ y, f (ω,y) ∂condExpKernel μ (past i) ω) :=
      Measurable.lintegral_kernel_prod_right (κ := condExpKernel μ (past i)) hf
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (S i ω ^ 2 + v) ∂μ := by
        simp_rw [ENNReal.ofReal_add (sq_nonneg _) hv]
        rw [lintegral_add_left (hQ.mono (hle i hi) le_rfl), lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, ∫⁻ y, f (ω,y) ∂condExpKernel μ (past i) ω ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hstep i hi] with ω hω
        exact hω (S i ω)
      _ = ∫⁻ ω, ∫⁻ y, f (ω,y) ∂condExpKernel μ (past i) ω ∂μ.trim (hle i hi) :=
        (lintegral_trim (hle i hi) hinner).symm
      _ = ∫⁻ y, f y ∂((μ.trim (hle i hi)) ⊗ₘ condExpKernel μ (past i)) :=
        (Measure.lintegral_compProd hf).symm
      _ = ∫⁻ ω, Q (i + 1) ω ∂μ := by
        rw [compProd_trim_condExpKernel (hle i hi), @lintegral_map Ω (Ω × Ω) mΩ ((past i).prod mΩ)
          μ f Function.diag hf hfdiag]
        simp only [f, Q, S, Function.diag, Finset.sum_range_succ]
  have hbound (n : ℕ) (hn : n ≤ M) : ENNReal.ofReal (n * v) ≤ ∫⁻ ω, Q n ω ∂μ := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hv]
      exact (add_le_add_left (ih (by omega)) _).trans (hsucc i (by omega))
  exact hbound M le_rfl

end Conditional

variable {L p D B : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- Each full-support step has conditional mean equal to the physical norm, even when
its partition, gauge and proposal depend on the history. -/
theorem torusPairedImportanceSample_conditionalMean {Labels Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : TorusGaugeSample L p D) (past : MeasurableSpace Ω) (hle : past ≤ mΩ)
    (block : Ω → TorusVertex L L → Labels) (G : Ω → TorusGauge L D)
    (q : ∀ ω, PMF (TorusPairedRecord (D := D) (block ω))) (hq : ∀ ω j, 0 < (q ω j).toReal)
    (X : Ω → ℝ) (hX : Measurable[mΩ] X) (hXint : Integrable X μ)
    (hlaw : ∀ᵐ ω ∂μ, @Measure.map Ω ℝ mΩ _ X (condExpKernel (mΩ := mΩ) μ past ω) =
      letI : MeasurableSpace (TorusPairedRecord (D := D) (block ω)) := ⊤
      (q ω).toMeasure.map (fun j ↦ torusPairedWeight x (block ω) (G ω) j / (q ω j).toReal)) :
    μ[X | past] =ᵐ[μ] fun _ ↦ torusGaugeNormSq x := by
  refine (condExp_ae_eq_integral_condExpKernel (mΩ := mΩ) hle hXint).trans ?_
  filter_upwards [hlaw] with ω hω
  let I := TorusPairedRecord (D := D) (block ω)
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  let w := torusPairedWeight x (block ω) (G ω)
  let f : I → ℝ := fun j ↦ w j / (q ω j).toReal
  change @Measure.map Ω ℝ mΩ _ X (condExpKernel (mΩ := mΩ) μ past ω) = (q ω).toMeasure.map f at hω
  have hf : Measurable f := Measurable.of_discrete
  calc
    _ = ∫ y : ℝ, y ∂(@Measure.map Ω ℝ mΩ _ X (condExpKernel (mΩ := mΩ) μ past ω)) :=
      (integral_map hX.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
    _ = ∫ j, f j ∂(q ω).toMeasure := by
      rw [hω]
      exact integral_map hf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    _ = ∑ j, w j := by
      rw [PMF.integral_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ (w j) (hq ω j).ne'
    _ = torusGaugeNormSq x := torusPairedWeight_sum x _ _

set_option maxHeartbeats 1200000 in
/-- Uniform sign control gives the conditional relative MSE bound for the actual paired
weights, with a new admissible partition, invertible gauge and full-support proposal at
each draw. The nonnegative integral includes proposals with infinite mean-square error. -/
theorem torusAdaptiveSampling_relativeMSE {Labels Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (x : TorusGaugeSample L p D) (hZ : 0 < torusGaugeNormSq x)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hgood : x ∉ torusLargeSignEvent Labels B s)
    (past : ℕ → MeasurableSpace Ω) (hle : ∀ i < M, past i ≤ mΩ)
    (block : ℕ → Ω → TorusVertex L L → Labels) (G : ℕ → Ω → TorusGauge L D)
    (hblock : ∀ i < M, ∀ ω, BlockComponentsBounded (torusGraph L L) (block i ω) B)
    (q : ∀ i ω, PMF (TorusPairedRecord (D := D) (block i ω)))
    (hq : ∀ i ω j, 0 < (q i ω j).toReal)
    (X : ℕ → Ω → ℝ) (hX : ∀ i < M, Measurable (X i))
    (hknown : ∀ j i, j < i → i < M → Measurable[past i] (X j))
    (hlaw : ∀ i < M, ∀ᵐ ω ∂μ, (condExpKernel μ (past i) ω).map (X i) =
      letI : MeasurableSpace (TorusPairedRecord (D := D) (block i ω)) := ⊤
      (q i ω).toMeasure.map (fun j ↦ torusPairedWeight x (block i ω) (G i ω) j / (q i ω j).toReal)) :
    ENNReal.ofReal ((s⁻¹ ^ 2 - 1) / M) ≤
      ∫⁻ ω, ENNReal.ofReal ((((∑ i ∈ Finset.range M, X i ω) / M - torusGaugeNormSq x) / torusGaugeNormSq x) ^ 2) ∂μ := by
  let Z := torusGaugeNormSq x
  let v := Z ^ 2 * (s⁻¹ ^ 2 - 1)
  have hv : 0 ≤ v := by
    have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs₁
    unfold v
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by nlinarith))
  have hstep (i : ℕ) (hi : i < M) : ∀ᵐ ω ∂μ, ∀ a : ℝ, ENNReal.ofReal (a ^ 2 + v) ≤
      ∫⁻ y, ENNReal.ofReal ((a + (X i y - Z)) ^ 2) ∂condExpKernel μ (past i) ω := by
    filter_upwards [hlaw i hi] with ω hω a
    let I := TorusPairedRecord (D := D) (block i ω)
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
    let w := torusPairedWeight x (block i ω) (G i ω)
    let f := fun y : ℝ ↦ ENNReal.ofReal ((a + (y - Z)) ^ 2)
    have hf : Measurable f := by fun_prop
    have hw : ∑ j, w j = Z := torusPairedWeight_sum x _ _
    have hWpos : 0 < ∑ j, w j := hw.symm ▸ (show 0 < Z from hZ)
    have hsign : (∑ j, w j) / (∑ j, |w j|) ≤ s := by
      rw [← torusRealGroupedSign_eq_paired x (block i ω) (G i ω)]
      exact le_of_not_gt (fun hgt ↦ hgood ⟨_, _, hblock i hi ω, hgt⟩)
    have hA : 0 < ∑ j, |w j| := hWpos.trans_le (Finset.sum_le_sum (fun j _ ↦ le_abs_self (w j)))
    have hvar := importanceVariance_ge_of_sign_bound w (fun j ↦ (q i ω j).toReal) (hq i ω)
      (pmf_real_mass_sum (q i ω)) hs hWpos.le (by simpa only [mul_comm s] using (div_le_iff₀ hA).mp hsign)
    change (condExpKernel μ (past i) ω).map (X i) = (q i ω).toMeasure.map (fun j ↦ w j / (q i ω j).toReal) at hω
    change _ ≤ ∫⁻ y, f (X i y) ∂condExpKernel μ (past i) ω
    rw [← lintegral_map hf (hX i hi), hω, lintegral_map hf (Measurable.of_discrete)]
    change _ ≤ ∫⁻ j, ENNReal.ofReal ((a + (w j / (q i ω j).toReal - Z)) ^ 2) ∂(q i ω).toMeasure
    rw [← hw, lintegral_importance_shift_sq _ _ (hq i ω)]
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add_right (by simpa only [hw, v] using hvar) _
  have hbound := lintegral_of_adaptive_steps M X Z v hv past hle hX hknown hstep
  let c := ((M : ℝ) * Z)⁻¹ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hZ' : Z ≠ 0 := hZ.ne'
  have hcoef : c * (M * v) = (s⁻¹ ^ 2 - 1) / M := by
    unfold c v
    field_simp [hM'.ne', hZ', hs.ne']
  have herror (ω : Ω) : (((∑ i ∈ Finset.range M, X i ω) / M - Z) / Z) ^ 2 =
      c * (∑ i ∈ Finset.range M, (X i ω - Z)) ^ 2 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hM'.ne', hZ']
  change _ ≤ ∫⁻ ω, ENNReal.ofReal ((((∑ i ∈ Finset.range M, X i ω) / M - Z) / Z) ^ 2) ∂μ
  simp_rw [herror, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_lt_top.ne]
  rw [← hcoef, ENNReal.ofReal_mul hc]
  gcongr

end PEPSProofs.GaugeGrouping
