import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat

/-! Atom and interval bounds for sums of independent fair signs in the random-minor
argument of `thm:signedlocalproducts`. The bound includes the empty sum. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped BigOperators

private theorem centralBinom_sq_bound (n : ℕ) :
    (2 * n + 1) * n.centralBinom ^ 2 ≤ 4 ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 by positivity)
    calc
      (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) =
          (2 * n + 3) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      _ = (4 * ((2 * n + 1) * (2 * n + 3))) * ((2 * n + 1) * n.centralBinom ^ 2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n + 1) ^ 2 * 16) * 4 ^ (2 * n) := Nat.mul_le_mul (by nlinarith) ih
      _ = (n + 1) ^ 2 * 4 ^ (2 * (n + 1)) := by rw [mul_add, pow_add]; ring

/-- A uniform bound for every binomial coefficient, including odd rows. -/
theorem choose_sq_bound (m k : ℕ) : (m + 1) * m.choose k ^ 2 ≤ 4 ^ m := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, m = 2 * n ∨ m = 2 * n + 1 := ⟨m / 2, by omega⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.choose_le_centralBinom k n) 2)).trans
      (centralBinom_sq_bound n)
  · have hmax := Nat.choose_le_middle k (2 * n + 1)
    rw [show (2 * n + 1) / 2 = n by omega] at hmax
    have hmid : 2 * (2 * n + 1).choose n = (n + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Nat.choose_succ_succ', show 2 * n + 1 = n + 1 + n by omega, Nat.choose_symm_add, two_mul]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by decide)
    calc
      4 * ((2 * n + 1 + 1) * (2 * n + 1).choose k ^ 2) =
          (2 * n + 1 + 1) * (2 * (2 * n + 1).choose k) ^ 2 := by ring
      _ ≤ (2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 hmax).trans_eq hmid) 2)
      _ ≤ 4 ^ (2 * (n + 1)) := centralBinom_sq_bound _
      _ = 4 * 4 ^ (2 * n + 1) := by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ']

/-- For m independent fair signs, any fixed number of positive signs
occurs with probability at most 1 / √(m+1). -/
theorem binomial_atom_bound (m k : ℕ) :
    (m.choose k : ℝ) / 2 ^ m ≤ 1 / Real.sqrt (m + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact_mod_cast choose_sq_bound m k

/-- The positive coordinates identify a Boolean vector of weight k
with a k-element subset of the coordinate type. -/
theorem card_hamming_weight (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    #{x : ι → Bool | #{i | x i = true} = k} = (Fintype.card ι).choose k := by
  have hs (s : Finset ι) : (univ.filter fun i ↦ decide (i ∈ s) = true) = s := by ext; simp
  calc
    #{x : ι → Bool | #{i | x i = true} = k} = #((univ : Finset ι).powersetCard k) := by
      refine card_bij' (fun x _ ↦ univ.filter fun i ↦ x i = true)
        (fun s _ i ↦ decide (i ∈ s)) ?_ ?_ ?_ ?_
      · exact fun _ hx ↦ mem_powersetCard_univ.mpr (mem_filter.mp hx).2
      · intro s hs'
        exact mem_filter.mpr ⟨mem_univ _, by rw [hs]; exact mem_powersetCard_univ.mp hs'⟩
      · intro x _
        funext i
        exact Bool.eq_iff_iff.mpr (by simp)
      · exact fun s _ ↦ hs s
    _ = (Fintype.card ι).choose k := by rw [card_powersetCard, card_univ]

/-- Uniform sampling of the full Boolean cube therefore bounds each weight atom. -/
theorem hamming_weight_atom_bound (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (𝔼 x : ι → Bool, if #{i | x i = true} = k then (1 : ℝ) else 0) ≤
      1 / Real.sqrt (Fintype.card ι + 1) := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, card_hamming_weight, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact binomial_atom_bound _ _

/-- The sum of fair signs is twice the Hamming weight minus the number of signs. -/
theorem fair_sign_sum_eq {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (∑ i, if x i = true then (1 : ℝ) else -1) =
      2 * (#{i | x i = true} : ℝ) - Fintype.card ι := by
  have h (i : ι) : (if x i = true then (1 : ℝ) else -1) =
      2 * (if x i = true then 1 else 0) - 1 := by cases x i <;> norm_num
  simp_rw [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_one]

-- Adjacent weights give values four units apart after multiplying the sum by two.
private theorem interval_weight_count (S : Finset ℕ) (m : ℕ) (c B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ k ∈ S, |c + 2 * (2 * (k : ℝ) - m)| ≤ B) :
    (S.card : ℝ) ≤ 1 + B := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simpa only [card_empty, Nat.cast_zero] using add_nonneg zero_le_one hB
  have hsub : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun k hk ↦ mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Nat.card_Icc, Nat.cast_sub ((S.min'_le_max' h).trans (Nat.le_succ _)),
    Nat.cast_succ]
  linarith only [hB, (abs_le.mp (hS _ (S.min'_mem h))).1, (abs_le.mp (hS _ (S.max'_mem h))).2]

/-- Uniform interval bound for a shift of twice a sum of independent fair signs.
Every possible Hamming weight contributes at most one atom. -/
theorem fair_sign_interval_bound (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c B : ℝ) (hB : 0 ≤ B) :
    (𝔼 x : ι → Bool, if |c + 2 * (∑ i, if x i = true then (1 : ℝ) else -1)| ≤ B
      then (1 : ℝ) else 0) ≤ (1 + B) * (1 / Real.sqrt (Fintype.card ι + 1)) := by
  let S := (range (Fintype.card ι + 1)).filter fun k : ℕ ↦
    |c + 2 * (2 * (k : ℝ) - Fintype.card ι)| ≤ B
  have hS := interval_weight_count S (Fintype.card ι) c B hB fun _ hk ↦ (mem_filter.mp hk).2
  calc
    _ = 𝔼 x : ι → Bool, ∑ k ∈ S, if #{i | x i = true} = k then (1 : ℝ) else 0 := by
      refine expect_congr rfl fun x _ ↦ ?_
      have hw : #{i | x i = true} < Fintype.card ι + 1 := Nat.lt_succ_of_le (card_le_univ _)
      rw [fair_sign_sum_eq, sum_ite_eq S _ (fun _ ↦ (1 : ℝ))]
      simp only [S, mem_filter, mem_range, hw, true_and]
    _ ≤ ∑ _k ∈ S, 1 / Real.sqrt (Fintype.card ι + 1) := by
      rw [expect_sum_comm]
      exact sum_le_sum fun k _ ↦ hamming_weight_atom_bound ι k
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)

end PEPSProofs.SignedLocalProduct
