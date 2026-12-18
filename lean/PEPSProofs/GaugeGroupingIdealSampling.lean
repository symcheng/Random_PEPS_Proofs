import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Binomial
import PEPSProofs.IndependentSampling

/-! The Fourier point-mass estimate for the ideal real paired proposal. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Interval NNReal unitInterval

namespace PEPSProofs.GaugeGrouping

noncomputable section

private def phase (j : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (j : ℂ) * Complex.I * (t : ℂ))

private theorem phase_mul (j k : ℤ) (t : ℝ) : phase j t * phase k t = phase (j + k) t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_phase (j : ℤ) :
    (∫ t : ℝ in -(Real.pi / 2)..Real.pi / 2, phase j t) = if j = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [phase, intervalIntegral.integral_const]
  · rw [ite_eq_right hj]
    let c := (2 : ℂ) * (j : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hj)) Complex.I_ne_zero
    change (∫ t : ℝ in -(Real.pi / 2)..Real.pi / 2, Complex.exp (c * (t : ℂ))) = 0
    rw [integral_exp_mul_complex hc]
    have ht : c * ((Real.pi / 2 : ℝ) : ℂ) =
        c * ((-(Real.pi / 2) : ℝ) : ℂ) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold c
      push_cast
      ring
    rw [ht, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private def coinCharacteristic (p t : ℝ) : ℂ :=
  (p : ℂ) * phase 1 t + (1 - (p : ℂ))

private def countMass (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private theorem coinCharacteristic_pow (p t : ℝ) (n : ℕ) :
    coinCharacteristic p t ^ n = ∑ j ∈ Finset.range (n + 1), (countMass n j p : ℂ) * phase j t := by
  unfold coinCharacteristic
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : phase 1 t ^ j = phase (j : ℤ) t := by
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, he]
  unfold countMass
  push_cast
  ring

/-- Fourier inversion for the binomial mass on an interval of length π,
using frequency two for the underlying sign lattice. -/
private theorem countMass_fourier (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in -(Real.pi / 2)..Real.pi / 2, coinCharacteristic p t ^ n * phase (-(k : ℤ)) t) =
      (countMass n k p : ℂ) * (Real.pi : ℂ) := by
  simp_rw [coinCharacteristic_pow, Finset.sum_mul, mul_assoc, phase_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_phase]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hn : (j : ℤ) + -(k : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hn, mul_zero]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (by omega)))
  · intro j _
    exact (by unfold phase; fun_prop : Continuous (fun t : ℝ ↦ (countMass n j p : ℂ) *
      phase ((j : ℤ) + -(k : ℤ)) t)).intervalIntegrable _ _

private theorem coinCharacteristic_norm_sq (p t : ℝ) :
    ‖coinCharacteristic p t‖ ^ 2 = 1 - 4 * p * (1 - p) * Real.sin t ^ 2 := by
  have harg : (2 : ℂ) * ((1 : ℤ) : ℂ) * Complex.I * (t : ℂ) =
      ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hphase : phase 1 t =
      (Real.cos (2 * t) : ℂ) + (Real.sin (2 * t) : ℂ) * Complex.I := by
    unfold phase
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold coinCharacteristic
  rw [hphase, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_mul, zero_add, add_zero]
  calc
    _ = p ^ 2 * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) +
        (1 - p) ^ 2 + 2 * p * (1 - p) * Real.cos (2 * t) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, Real.cos_two_mul_eq_one_sub]; ring

private def gaussianRate : ℝ := 3 / (2 * Real.pi ^ 2)

private theorem gaussianRate_pos : 0 < gaussianRate := by unfold gaussianRate; positivity

private theorem coinCharacteristic_norm_le {p t : ℝ} (hp₀ : 1 / 2 ≤ p) (hp₁ : p ≤ 3 / 4)
    (ht : |t| ≤ Real.pi / 2) : ‖coinCharacteristic p t‖ ≤ Real.exp (-gaussianRate * t ^ 2) := by
  have hp : 3 / 4 ≤ 4 * p * (1 - p) := by
    nlinarith [mul_nonneg (show 0 ≤ p - 1 / 4 by linarith) (sub_nonneg.mpr hp₁)]
  have hsin : (2 / Real.pi) ^ 2 * t ^ 2 ≤ Real.sin t ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2 / Real.pi * |t| by positivity)
      (Real.mul_abs_le_abs_sin ht) 2
    simpa only [mul_pow, sq_abs] using h
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [coinCharacteristic_norm_sq]
  calc
    _ ≤ 1 - (2 * gaussianRate * t ^ 2) := by
      have h := mul_le_mul hp hsin (by positivity) (by positivity)
      have hrate : 3 / 4 * ((2 / Real.pi) ^ 2 * t ^ 2) = 2 * gaussianRate * t ^ 2 := by
        unfold gaussianRate
        ring
      rw [hrate] at h
      linarith
    _ ≤ Real.exp (-(2 * gaussianRate * t ^ 2)) := Real.one_sub_le_exp_neg _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by norm_num only [Nat.cast_ofNat]; ring)

/-- A binomial count with bias in `[1/2, 3/4]` puts at most `2 / √n` mass at each count. -/
theorem binomial_pointMass_le_two_div_sqrt (n k : ℕ) (hn : 0 < n) (p : unitInterval)
    (hp₀ : 1 / 2 ≤ (p : ℝ)) (hp₁ : (p : ℝ) ≤ 3 / 4) :
    (binomial n p).real {k} ≤ 2 / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hk : k ≤ n
  · let f : ℝ → ℂ := fun t ↦ coinCharacteristic p t ^ n * phase (-(k : ℤ)) t
    let g : ℝ → ℝ := fun t ↦ Real.exp (-(gaussianRate * n) * t ^ 2)
    have ha : 0 < gaussianRate * (n : ℝ) := mul_pos gaussianRate_pos hn'
    have hab : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hphase (j : ℤ) (t : ℝ) : ‖phase j t‖ = 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hfg (t : ℝ) (ht : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) : ‖f t‖ ≤ g t := by
      have ht' : |t| ≤ Real.pi / 2 := abs_le.mpr ht
      have h := pow_le_pow_left₀ (norm_nonneg (coinCharacteristic p t))
        (coinCharacteristic_norm_le hp₀ hp₁ ht') n
      simp only [f, norm_mul, norm_pow, hphase, mul_one]
      rw [← Real.exp_nat_mul] at h
      convert h using 2
      ring
    have hf : Continuous f := by unfold f coinCharacteristic phase; fun_prop
    have hg : Integrable g := integrable_exp_neg_mul_sq ha
    have hπ : ‖∫ t in -(Real.pi / 2)..Real.pi / 2, f t‖ =
        (binomial n p).real {k} * Real.pi := by
      change ‖∫ t in -(Real.pi / 2)..Real.pi / 2,
        coinCharacteristic p t ^ n * phase (-(k : ℤ)) t‖ = _
      have hm : 0 ≤ (binomial n p).real {k} := measureReal_nonneg
      rw [countMass_fourier _ _ _ hk, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hm' : countMass n k (p : ℝ) = (binomial n p).real {k} := by
        rw [binomial_real_singleton]; rfl
      rw [hm', Real.norm_of_nonneg hm]
    have hgauss : Real.sqrt (Real.pi / (gaussianRate * n)) ≤ 2 / Real.sqrt n * Real.pi := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt hn'.le]
      apply (div_le_iff₀ ha).2
      have hcancel : (2 : ℝ) ^ 2 / n * Real.pi ^ 2 * (gaussianRate * n) = 6 := by
        unfold gaussianRate
        field_simp [hn'.ne', Real.pi_ne_zero]
        ring
      rw [hcancel]
      linarith [Real.pi_lt_four]
    refine (le_of_mul_le_mul_right ?_ Real.pi_pos)
    calc
      _ = ‖∫ t in -(Real.pi / 2)..Real.pi / 2, f t‖ := hπ.symm
      _ ≤ ∫ t in -(Real.pi / 2)..Real.pi / 2, ‖f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in -(Real.pi / 2)..Real.pi / 2, g t :=
        intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable _ _)
          hg.intervalIntegrable hfg
      _ ≤ ∫ t, g t := by
        rw [intervalIntegral.integral_of_le hab]
        exact integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le) hg
      _ = Real.sqrt (Real.pi / (gaussianRate * n)) := integral_gaussian _
      _ ≤ _ := hgauss
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

/-- A count `k` of positive draws gives signed sum `2k - n`. -/
noncomputable def idealSuccessfulCounts (n : ℕ) (s ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun k ↦ (2 * (k : ℝ) - n) ∈
    Set.Icc ((1 - ε) * n * s) ((1 + ε) * n * s)

theorem mem_idealSuccessfulCounts {n k : ℕ} {s ε : ℝ} :
    k ∈ idealSuccessfulCounts n s ε ↔
      k ≤ n ∧ (1 - ε) * n * s ≤ 2 * (k : ℝ) - n ∧
        2 * (k : ℝ) - n ≤ (1 + ε) * n * s := by
  classical
  simp [idealSuccessfulCounts]

theorem idealSuccessfulCounts_card_le (n : ℕ) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    ((idealSuccessfulCounts n s ε).card : ℝ) ≤ 1 + ε * n * s := by
  let A := idealSuccessfulCounts n s ε
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    let b := A.max' hA
    have ha : a ∈ A := A.min'_mem hA
    have hb : b ∈ A := A.max'_mem hA
    have hab : a ≤ b := A.min'_le b hb
    have hcard : A.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      apply Finset.card_le_card
      intro k hk
      exact Finset.mem_Icc.mpr ⟨A.min'_le k hk, A.le_max' k hk⟩
    have hlen : (b : ℝ) - a ≤ ε * n * s := by
      have hlow := (mem_idealSuccessfulCounts.mp ha).2.1
      have hhigh := (mem_idealSuccessfulCounts.mp hb).2.2
      linarith only [hlow, hhigh]
    calc
      (A.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (b : ℝ) + 1 - a := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      _ ≤ _ := by linarith
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change (A.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

theorem idealSuccessfulCounts_nonempty_imp {n : ℕ} (hn : 0 < n) {s ε : ℝ}
    (hs : 0 < s) (hε : ε < 1) (h : (idealSuccessfulCounts n s ε).Nonempty) :
    1 ≤ (1 + ε) * n * s := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨_, hlow, hhigh⟩ := mem_idealSuccessfulCounts.mp hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 * (k : ℝ) - n :=
    (mul_pos (mul_pos (sub_pos.mpr hε) hn') hs).trans_le hlow
  have hposZ : (0 : ℤ) < 2 * (k : ℤ) - n := by exact_mod_cast hpos
  have hstep : (1 : ℝ) ≤ 2 * (k : ℝ) - n := by
    exact_mod_cast (show (1 : ℤ) ≤ 2 * (k : ℤ) - n by omega)
  exact hstep.trans hhigh

/-- The success probability for the binomial number of positive draws. -/
def idealCountSuccessProbability (n : ℕ) (p : unitInterval) (s ε : ℝ) : ℝ :=
  (binomial n p).real (idealSuccessfulCounts n s ε : Set ℕ)

theorem idealCountSuccessProbability_eq_zero {n : ℕ} (hn : 0 < n) (p : unitInterval)
    {s ε : ℝ} (hs : 0 < s) (hε : ε < 1) (h : (1 + ε) * n * s < 1) :
    idealCountSuccessProbability n p s ε = 0 := by
  have hA : ¬(idealSuccessfulCounts n s ε).Nonempty :=
    fun hA ↦ (not_le_of_gt h) (idealSuccessfulCounts_nonempty_imp hn hs hε hA)
  simp [idealCountSuccessProbability, Finset.not_nonempty_iff_eq_empty.mp hA]

private theorem idealCountSuccessProbability_le_card {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (hp₀ : 1 / 2 ≤ (p : ℝ)) (hp₁ : (p : ℝ) ≤ 3 / 4) (s ε : ℝ) :
    idealCountSuccessProbability n p s ε ≤
      (idealSuccessfulCounts n s ε).card * (2 / Real.sqrt n) := by
  let A := idealSuccessfulCounts n s ε
  have hA : (A : Set ℕ) = ⋃ k ∈ A, ({k} : Set ℕ) := by
    ext k
    simp
  change (binomial n p).real (A : Set ℕ) ≤ _
  rw [hA]
  calc
    _ ≤ ∑ k ∈ A, (binomial n p).real {k} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ A, (2 / Real.sqrt n) :=
      Finset.sum_le_sum fun k _ ↦ binomial_pointMass_le_two_div_sqrt n k hn p hp₀ hp₁
    _ = _ := by simp [A]

/-- The success probability in the sample-size regime of the ideal-proposal corollary. -/
theorem idealCountSuccessProbability_le {n : ℕ} (hn : 0 < n) (p : unitInterval)
    {s ε δ : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (hp : (p : ℝ) = (1 + s) / 2)
    (hε : 0 < ε) (hε' : ε < 1) (hsize : (n : ℝ) ≤ s ^ (-2 + δ)) :
    idealCountSuccessProbability n p s ε ≤ 3 * Real.sqrt s + 2 * s ^ (δ / 2) := by
  by_cases hA : (idealSuccessfulCounts n s ε).Nonempty
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hp₀ : 1 / 2 ≤ (p : ℝ) := by rw [hp]; linarith
    have hp₁ : (p : ℝ) ≤ 3 / 4 := by rw [hp]; linarith
    have hns : 1 ≤ 2 * (n : ℝ) * s := calc
      1 ≤ (1 + ε) * n * s := idealSuccessfulCounts_nonempty_imp hn hs hε' hA
      _ ≤ _ := by
        gcongr
        linarith
    have hfirst : 2 / Real.sqrt n ≤ 3 * Real.sqrt s := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [div_pow, mul_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt hs.le]
      apply (div_le_iff₀ hn').2
      nlinarith only [hns]
    have hsqrtn : Real.sqrt n ≤ s ^ (-1 + δ / 2) := by
      have h := Real.rpow_le_rpow hn'.le hsize (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [← Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le] at h
      convert h using 2
      ring
    have hsecond : 2 * ε * s * Real.sqrt n ≤ 2 * s ^ (δ / 2) := calc
      _ ≤ 2 * s * s ^ (-1 + δ / 2) := by
        have hh := mul_le_mul_of_nonneg_right hε'.le (show 0 ≤ 2 * s * Real.sqrt n by positivity)
        calc
          _ ≤ 2 * s * Real.sqrt n := by nlinarith only [hh]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsqrtn (by positivity)
      _ = _ := by
        conv_lhs => rw [mul_assoc]; enter [2, 1]; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs]
        congr 2
        ring
    have hproduct : (1 + ε * n * s) * (2 / Real.sqrt n) =
        2 / Real.sqrt n + 2 * ε * s * Real.sqrt n := by
      field_simp [hsqrt.ne']
      rw [Real.sq_sqrt hn'.le]
      ring
    calc
      _ ≤ (idealSuccessfulCounts n s ε).card * (2 / Real.sqrt n) :=
        idealCountSuccessProbability_le_card hn p hp₀ hp₁ s ε
      _ ≤ (1 + ε * n * s) * (2 / Real.sqrt n) := by
        exact mul_le_mul_of_nonneg_right (idealSuccessfulCounts_card_le n hs.le hε.le) (by positivity)
      _ = _ := hproduct
      _ ≤ _ := add_le_add hfirst hsecond
  · simp only [idealCountSuccessProbability, Finset.not_nonempty_iff_eq_empty.mp hA,
      Finset.coe_empty, measureReal_empty]
    positivity

section FiniteProposal

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Under the minimum-variance proposal, a positive paired weight is drawn with
probability `(1 + s) / 2`, where `s` is the real average sign. -/
theorem idealProposal_positiveMass (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|)) :
    q.toMeasure.real {i | 0 < w i} = (1 + (∑ i, w i) / (∑ i, |w i|)) / 2 := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
  have hS : (S : Set ι) = {i | 0 < w i} := by ext i; simp [S]
  have hpos : 2 * ∑ i ∈ S, |w i| = (∑ i, |w i|) + ∑ i, w i := by
    simp only [S, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rw [abs_of_pos hi]; ring
    · rw [abs_of_nonpos (le_of_not_gt hi)]; ring
  rw [← hS, measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun i _ ↦ q.apply_ne_top i)]
  simp_rw [hq, ← Finset.sum_div]
  field_simp [hA.ne']
  linarith only [hpos]

omit [Fintype ι] in
private theorem map_positiveWeight_eq_bernoulliMeasure (w : ι → ℝ) (q : PMF ι)
    (p : unitInterval) (hp : q.toMeasure.real {i | 0 < w i} = (p : ℝ)) :
    q.toMeasure.map (fun i ↦ 0 < w i) = bernoulliMeasure True False p := by
  classical
  have hm : Measurable (fun i ↦ 0 < w i) := Measurable.of_discrete
  have htrue : (fun i ↦ 0 < w i) ⁻¹' ({True} : Set Prop) = {i | 0 < w i} := by
    ext i
    simp
  have hfalse : (fun i ↦ 0 < w i) ⁻¹' ({False} : Set Prop) = {i | 0 < w i}ᶜ := by
    ext i
    simp
  apply Measure.ext_of_singleton
  intro a
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [Measure.map_apply hm (measurableSet_singleton a)]
  change q.toMeasure.real ((fun i ↦ 0 < w i) ⁻¹' {a}) = (bernoulliMeasure True False p).real {a}
  by_cases ha : a
  · have e : a = True := eq_true ha
    simp [e, htrue, hp]
  · have e : a = False := eq_false ha
    simp [e, hfalse, measureReal_compl (MeasurableSet.of_discrete :
      MeasurableSet {i | 0 < w i}), hp]

omit [Fintype ι] in
/-- The number of positive paired weights in independent draws has the binomial law. -/
theorem idealProposal_positiveCount_law (n : ℕ) (w : ι → ℝ) (q : PMF ι)
    (p : unitInterval) (hp : q.toMeasure.real {i | 0 < w i} = (p : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ q.toMeasure).map
      (fun ω ↦ Set.ncard {i | 0 < w (ω i)}) = binomial n p := by
  let μ := Measure.pi fun _ : Fin n ↦ q.toMeasure
  let f := fun (ω : Fin n → ι) (i : Fin n) ↦ 0 < w (ω i)
  let g := fun (b : Fin n → Prop) ↦ {i | b i}
  have hm : Measurable (fun i ↦ 0 < w i) := Measurable.of_discrete
  have hf : Measurable f := Measurable.of_eval fun i ↦ hm.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_setOfPred
  have hbin : μ.map f = Measure.pi (fun _ : Fin n ↦ bernoulliMeasure True False p) := by
    rw [Measure.pi_map_pi (fun _ : Fin n ↦ hm.aemeasurable),
      map_positiveWeight_eq_bernoulliMeasure w q p hp]
  have hset : μ.map (g ∘ f) = setBernoulli (Set.univ : Set (Fin n)) p := by
    rw [← Measure.map_map hg hf, hbin, setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [Set.mem_univ, g]
  change μ.map (Set.ncard ∘ g ∘ f) = _
  rw [← Measure.map_map (by fun_prop : Measurable (Set.ncard : Set (Fin n) → ℕ)) (hg.comp hf), hset]
  apply Measure.ext_of_singleton
  intro k
  rw [map_ncard_setBernoulli_singleton Set.finite_univ p k, binomial_singleton]
  simp

private theorem idealProposal_sample_sign_ae (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|)) :
    ∀ᵐ i ∂q.toMeasure, w i / (q i).toReal = (∑ j, |w j|) * (if 0 < w i then 1 else -1) := by
  classical
  have hnz : ∀ᵐ i ∂q.toMeasure, w i ≠ 0 := by
    rw [ae_iff]
    apply (q.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete).mpr
    refine Set.disjoint_left.mpr fun i hi hz ↦ ?_
    have hz' : w i = 0 := by simpa using hz
    have hqz : (q i).toReal = 0 := by simp [hq, hz']
    apply (q.mem_support_iff i).mp hi
    rw [← ENNReal.ofReal_toReal (q.apply_ne_top i), hqz, ENNReal.ofReal_zero]
  filter_upwards [hnz] with i hi
  by_cases hw : 0 < w i
  · rw [hq, abs_of_pos hw, ite_eq_left hw, div_div_eq_mul_div]
    field_simp [hw.ne', hA.ne']
  · have hw' : w i < 0 := lt_of_le_of_ne (le_of_not_gt hw) hi
    rw [hq, abs_of_neg hw', ite_eq_right hw, div_div_eq_mul_div]
    field_simp [hi, hA.ne']

private theorem idealProposal_signedSum_ae (n : ℕ) (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|)) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure),
      (∑ i, w (ω i) / (q (ω i)).toReal) =
        (∑ j, |w j|) * (2 * ({i | 0 < w (ω i)} : Set (Fin n)).ncard - n) := by
  classical
  have hgood : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure),
      ∀ i, w (ω i) / (q (ω i)).toReal = (∑ j, |w j|) * (if 0 < w (ω i) then 1 else -1) :=
    Filter.eventually_all.2 fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ q.toMeasure) i).quasiMeasurePreserving.tendsto_ae
        (idealProposal_sample_sign_ae w q hA hq)
  filter_upwards [hgood] with ω hω
  simp_rw [hω, ← Finset.mul_sum]
  congr 1
  have hsign (i : Fin n) : (if 0 < w (ω i) then (1 : ℝ) else -1) =
      2 * (if 0 < w (ω i) then (1 : ℝ) else 0) - 1 := by
    split_ifs <;> norm_num
  simp_rw [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rw [Set.ncard_eq_toFinset_card]
  simp

/-- Relative-error success of the mean of `n` independent real importance samples. -/
def idealProposalSuccessProbability (n : ℕ) (w : ι → ℝ) (q : PMF ι) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ q.toMeasure).real
    {ω | |(∑ i, w (ω i) / (q (ω i)).toReal) / n - ∑ j, w j| ≤ ε * ∑ j, w j}

theorem idealProposalSuccessProbability_eq_count {n : ℕ} (hn : 0 < n) (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|))
    (p : unitInterval) (ε : ℝ) {s : ℝ} (hs : s = (∑ i, w i) / (∑ i, |w i|))
    (hp : (p : ℝ) = (1 + s) / 2) :
    idealProposalSuccessProbability n w q ε = idealCountSuccessProbability n p s ε := by
  let μ := Measure.pi fun _ : Fin n ↦ q.toMeasure
  let K := fun ω : Fin n → ι ↦ ({i | 0 < w (ω i)} : Set (Fin n)).ncard
  let A := ∑ i, |w i|
  let c := A / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := div_pos hA hn'
  have hZ : (∑ j, w j) = c * ((n : ℝ) * s) := by
    rw [hs]
    change _ = A / (n : ℝ) * (n * ((∑ j, w j) / A))
    field_simp [hn'.ne', hA.ne']
    exact (mul_div_cancel_right₀ _ hA.ne').symm
  have hK : Measurable K := Measurable.of_discrete
  have hlaw : μ.map K = binomial n p :=
    idealProposal_positiveCount_law n w q p (by rw [hp, hs]; exact idealProposal_positiveMass w q hA hq)
  calc
    _ = μ.real (K ⁻¹' (idealSuccessfulCounts n s ε : Set ℕ)) := by
      unfold idealProposalSuccessProbability
      apply measureReal_congr
      filter_upwards [idealProposal_signedSum_ae n w q hA hq] with ω hω
      apply propext
      change (|(∑ i, w (ω i) / (q (ω i)).toReal) / n - (∑ j, w j)| ≤ ε * (∑ j, w j)) ↔
        K ω ∈ idealSuccessfulCounts n s ε
      have hmean : (∑ i, w (ω i) / (q (ω i)).toReal) / n = c * (2 * (K ω : ℝ) - n) := by
        rw [hω]
        change (A * (2 * (K ω : ℝ) - n)) / n = (A / n) * (2 * (K ω : ℝ) - n)
        ring
      have hbound : ε * (c * ((n : ℝ) * s)) = c * (ε * n * s) := by ring
      rw [hmean, hZ, hbound, ← mul_sub, abs_mul, abs_of_pos hc, mul_le_mul_iff_right₀ hc,
        abs_le, mem_idealSuccessfulCounts]
      have hKn : K ω ≤ n := by simpa [K] using Set.ncard_le_card ({i | 0 < w (ω i)} : Set (Fin n))
      constructor
      · rintro ⟨hlo, hhi⟩
        exact ⟨hKn, by linarith only [hlo], by linarith only [hhi]⟩
      · rintro ⟨_, hlo, hhi⟩
        exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    _ = _ := by
      unfold idealCountSuccessProbability
      rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply hK MeasurableSet.of_discrete]

/-- The two success bounds of `cor:gaugeideal` for the actual ideal proposal. -/
theorem idealProposal_success_bounds {n : ℕ} (hn : 0 < n) (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|))
    {s ε : ℝ} (hs : s = (∑ i, w i) / (∑ i, |w i|)) (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((1 + ε) * n * s < 1 → idealProposalSuccessProbability n w q ε = 0) ∧
      (∀ δ : ℝ, 0 < δ → δ < 2 → (n : ℝ) ≤ s ^ (-2 + δ) →
        idealProposalSuccessProbability n w q ε ≤ 3 * Real.sqrt s + 2 * s ^ (δ / 2)) := by
  let p : unitInterval := ⟨(1 + s) / 2, by constructor <;> linarith⟩
  have he := idealProposalSuccessProbability_eq_count hn w q hA hq p ε hs rfl
  constructor
  · intro h
    rw [he]
    exact idealCountSuccessProbability_eq_zero hn p hs₀ hε₁ h
  · intro δ _ _ hsize
    rw [he]
    exact idealCountSuccessProbability_le hn p hs₀ hs₁ rfl hε₀ hε₁ hsize

/-- A sign bound `s ≤ exp (-b)` gives exponentially small relative-error success
at the allowed sample sizes. For the fixed-width event in the manuscript, `b = cN`. -/
theorem idealProposal_success_le_exp {n : ℕ} (hn : 0 < n) (w : ι → ℝ) (q : PMF ι)
    (hA : 0 < ∑ i, |w i|) (hq : ∀ i, (q i).toReal = |w i| / (∑ j, |w j|))
    {s ε δ b : ℝ} (hs : s = (∑ i, w i) / (∑ i, |w i|)) (hs₀ : 0 < s) (hs₁ : s ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 2) (hsign : s ≤ Real.exp (-b))
    (hnorm : (n : ℝ) ≤ Real.exp ((2 - δ) * b)) :
    idealProposalSuccessProbability n w q ε ≤
      3 * Real.exp (-b / 2) + 2 * Real.exp (-b * (δ / 2)) := by
  have hsize : (n : ℝ) ≤ s ^ (-2 + δ) := calc
    _ ≤ Real.exp ((2 - δ) * b) := hnorm
    _ = Real.exp (-b) ^ (-2 + δ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      exact congrArg Real.exp (by ring)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hs₀ hsign (by linarith)
  have hmain := (idealProposal_success_bounds hn w q hA hq hs hs₀ hs₁ hε₀ hε₁).2 δ hδ₀ hδ₁ hsize
  have hfirst : Real.sqrt s ≤ Real.exp (-b / 2) := calc
    _ ≤ Real.sqrt (Real.exp (-b)) := Real.sqrt_le_sqrt hsign
    _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  have hsecond : s ^ (δ / 2) ≤ Real.exp (-b * (δ / 2)) := calc
    _ ≤ Real.exp (-b) ^ (δ / 2) := Real.rpow_le_rpow hs₀.le hsign (by positivity)
    _ = _ := by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  exact hmain.trans (by gcongr)

end FiniteProposal

end

end PEPSProofs.GaugeGrouping
