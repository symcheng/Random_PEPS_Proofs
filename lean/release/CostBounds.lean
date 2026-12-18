import PEPSProofs.TorusContourReduction
import PEPSProofs.FullObservables

/-! Polynomial upper bounds for the *actual* composite budget expressions.
Constants and natural degrees are chosen before N and both tolerances.
In particular this tests the support-size and four-output formulas, not
just whether an estimator was assigned some named budget. -/

namespace PEPSProofs.Release

open FrontierFive TorusArithmetic

def PolynomialCost (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ,
    ∀ N : ℕ, 1 ≤ N → ∀ ε η : ℝ, 0 < ε → ε ≤ 1 → 0 < η → η ≤ 1 →
      |f N ε η| ≤ K * (N / (ε * η)) ^ d

namespace PolynomialCost

variable {f g : ℕ → ℝ → ℝ → ℝ}

theorem scale_ge {N : ℕ} (hN : 1 ≤ N) {ε η : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hh : 0 < η) (hh' : η ≤ 1) :
    1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ N / (ε * η) := by
  refine ⟨by exact_mod_cast hN, ?_⟩
  exact le_div_iff₀ (mul_pos he hh) |>.mpr
    (mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left hh.le he').trans hh'))

theorem add (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun N ε η ↦ f N ε η + g N ε η) := by
  obtain ⟨A, hA, a, ha⟩ := hf
  obtain ⟨B, hB, b, hb⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, max a b, ?_⟩
  intro N hN ε η he he' hh hh'
  obtain ⟨h, h'⟩ := scale_ge hN he he' hh hh'
  rw [add_mul]
  apply (abs_add_le _ _).trans
  exact add_le_add ((ha N hN ε η he he' hh hh').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (h.trans h') (le_max_left _ _)) hA))
    ((hb N hN ε η he he' hh hh').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (h.trans h') (le_max_right _ _)) hB))

theorem mul (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun N ε η ↦ f N ε η * g N ε η) := by
  obtain ⟨A, hA, a, ha⟩ := hf
  obtain ⟨B, hB, b, hb⟩ := hg
  refine ⟨A * B, mul_nonneg hA hB, a + b, ?_⟩
  intro N hN ε η he he' hh hh'
  rw [abs_mul, pow_add, mul_mul_mul_comm A]
  exact mul_le_mul (ha N hN ε η he he' hh hh') (hb N hN ε η he he' hh hh')
    (abs_nonneg _) (by positivity)

theorem const (c : ℝ) : PolynomialCost (fun _ _ _ ↦ c) := by
  refine ⟨|c|, abs_nonneg _, 0, ?_⟩
  intros
  simp

theorem size : PolynomialCost (fun N _ _ ↦ (N : ℝ)) := by
  refine ⟨1, by norm_num, 1, ?_⟩
  intro N hN ε η he he' hh hh'
  rw [one_mul, pow_one, abs_of_nonneg (Nat.cast_nonneg N)]
  exact (scale_ge hN he he' hh hh').2

theorem power (a : ℝ) : PolynomialCost (fun N ε η ↦ ((N : ℝ) / (ε * η)) ^ a) := by
  refine ⟨1, by norm_num, ⌈a⌉₊, ?_⟩
  intro N hN ε η he he' hh hh'
  obtain ⟨h, h'⟩ := scale_ge hN he he' hh hh'
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h.trans h') (Nat.le_ceil _)

/-- A fixed split of the error and failure probability does not change
the degree. The two split factors cannot depend on size or accuracy. -/
theorem split_budget (hf : PolynomialCost f) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PolynomialCost (fun N ε η ↦ f N (ε / a) (η / b)) := by
  obtain ⟨A, hA, d, hd⟩ := hf
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  refine ⟨A * (a * b) ^ d, by positivity, d, ?_⟩
  intro N hN ε η he he' hh hh'
  have h := hd N hN (ε / a) (η / b) (div_pos he ha') ((div_le_one ha').mpr (he'.trans ha))
    (div_pos hh hb') ((div_le_one hb').mpr (hh'.trans hb))
  apply h.trans_eq
  have hbase : (N : ℝ) / (ε / a * (η / b)) = a * b * (N / (ε * η)) := by
    rw [div_mul_div_comm, div_div_eq_mul_div, mul_comm (N : ℝ), mul_div_assoc]
  rw [hbase, mul_pow, mul_assoc]

theorem cap {p : ℕ} [NeZero p] (m : ℕ) : (1 : ℝ) ≤ outcomeCap p m := by
  have h : 0 < outcomeCap p m := by exact_mod_cast outcomeCap_pos p m
  exact_mod_cast (show 1 ≤ outcomeCap p m from h)

theorem norm (D p : ℕ) (C β : ℝ) :
    PolynomialCost (fun N ε η ↦ uniformNormCostBound N D p C β ε η) := by
  unfold uniformNormCostBound
  exact ((const _).mul size).mul (power _)

theorem projector (D p m : ℕ) (K β : ℝ) :
    PolynomialCost (fun N ε η ↦ torusProjectorCostBound N D p m K β ε η) := by
  unfold torusProjectorCostBound
  exact (const _).mul (power _)

theorem observable (D p m : ℕ) [NeZero p] (K β : ℝ) :
    PolynomialCost (fun N ε η ↦ torusObservableCostBound N D p m K β ε η) := by
  unfold torusObservableCostBound
  exact (const _).mul ((const _).add
    ((projector D p m K β).split_budget (cap m) (cap m)))

theorem uniform_outputs (D p m : ℕ) [NeZero p] (C β : ℝ) :
    PolynomialCost (fun N ε η ↦ uniformObservablesCostBound N D p m C β ε η) := by
  let M := max m 2
  let K := 2 * fixedReadoutConstant D p M C
  let K' := 2 * fixedReadoutConstant D p 2 C
  have proj := ((projector D p M K (β / 4)).split_budget
    (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 2)).add
      ((norm D p C β).split_budget (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 2))
  have pair := (observable D p 2 K' (β / 4)).split_budget
    (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3)
  have cost := ((proj.add (const 1)).add (observable D p M K (β / 4))).add
    (((const ((p : ℝ) ^ 4)).add ((const 3).mul pair)).add (const 2))
  simpa only [div_one, uniformObservablesCostBound, K, K', M] using cost.split_budget (le_refl 1) (by norm_num : (1 : ℝ) ≤ 3)

theorem five_norm (p : ℕ) :
    PolynomialCost (fun N ε η ↦ fiveTorusNormCostBound N p ε η) := by
  unfold fiveTorusNormCostBound
  exact ((const _).mul size).mul (power _)

theorem five_observable (p m : ℕ) [NeZero p] :
    PolynomialCost (fun N ε η ↦ fiveObservableCostBound N p m ε η) := by
  unfold fiveObservableCostBound
  exact (const _).mul ((const _).add
    ((const _).mul ((power _).split_budget (cap m) (cap m))))

theorem scaled (a c : ℝ) (hc : 1 ≤ c) :
    PolynomialCost (fun N ε η ↦ (c * N / (ε * η)) ^ a) := by
  have h := (power a).split_budget hc (le_refl 1)
  simpa only [div_mul_div_comm, div_div_eq_mul_div, mul_one, mul_comm _ c] using h

theorem five_outputs (p m : ℕ) [NeZero p] :
    PolynomialCost (fun N ε η ↦ fiveFullObservablesCostBound N p m ε η) := by
  let a := 16 * m
  let b := 24 * m + 8
  let βq := 2 * (1 / 400 : ℝ)
  let u := 2 * a * Real.log 5 / βq
  let v := 64 * Real.log 5 / fiveFrontierDecayExponent
  let Cq := (3 * p * m + 6 * p + 21) * (5 : ℝ) ^ (a + b) *
    prefixRadiusFactor (2 * fiveFixedReadoutConstant p m) βq ^ u
  let Cz := (6 * p + 27) * (5 : ℝ) ^ (64 : ℕ) *
    prefixRadiusFactor (((p : ℝ) / (p - 1)) * fiveFrontierDecayConstant) fiveFrontierDecayExponent ^ v
  have proj := ((const Cq).mul (scaled u 6 (by norm_num))).add
    (((const Cz).mul size).mul (scaled (2 * v) 6 (by norm_num)))
  have pair := (five_observable p 2).split_budget
    (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 3)
  have cost := ((proj.add (const 1)).add (five_observable p m)).add
    (((const ((p : ℝ) ^ 4)).add ((const 3).mul pair)).add (const 2))
  simpa only [div_one, fiveFullObservablesCostBound, Cq, Cz, u, v, βq, a, b] using
    cost.split_budget (le_refl 1) (by norm_num : (1 : ℝ) ≤ 3)

theorem frontier_norm (D p : ℕ) (c : ℝ) :
    PolynomialCost (fun N ε η ↦ fullFrontierNormCostBound N D p c ε η) := by
  let k := ⌈2 * (64 * Real.log D / c)⌉₊
  have hk := power (k : ℝ)
  simp only [Real.rpow_natCast] at hk
  unfold fullFrontierNormCostBound
  exact ((const _).mul size).mul hk

end PolynomialCost
end PEPSProofs.Release

#print axioms PEPSProofs.Release.PolynomialCost.scale_ge
#print axioms PEPSProofs.Release.PolynomialCost.add
#print axioms PEPSProofs.Release.PolynomialCost.mul
#print axioms PEPSProofs.Release.PolynomialCost.const
#print axioms PEPSProofs.Release.PolynomialCost.size
#print axioms PEPSProofs.Release.PolynomialCost.power
#print axioms PEPSProofs.Release.PolynomialCost.split_budget
#print axioms PEPSProofs.Release.PolynomialCost.cap
#print axioms PEPSProofs.Release.PolynomialCost.norm
#print axioms PEPSProofs.Release.PolynomialCost.projector
#print axioms PEPSProofs.Release.PolynomialCost.observable
#print axioms PEPSProofs.Release.PolynomialCost.uniform_outputs
#print axioms PEPSProofs.Release.PolynomialCost.five_norm
#print axioms PEPSProofs.Release.PolynomialCost.five_observable
#print axioms PEPSProofs.Release.PolynomialCost.scaled
#print axioms PEPSProofs.Release.PolynomialCost.five_outputs
#print axioms PEPSProofs.Release.PolynomialCost.frontier_norm
