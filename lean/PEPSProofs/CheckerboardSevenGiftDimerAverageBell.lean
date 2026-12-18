import PEPSProofs.CheckerboardSevenGiftDimerGammaRecurrence

/-! A finite cycle expansion of the Gaussian recipient's conditional
positive moments. Ordered compositions implement the Bell recurrence
with exact rational coefficients. -/

open Matrix
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Each row lists cycle lengths and its exact weight in the
exponential generating coefficient of the weighted Gaussian moment. -/
def dimerBellCycleRows (a : ℕ) : ℕ → List (List ℕ × ℚ)
  | 0 => [([], 1)]
  | k + 1 => (List.range (k + 1)).flatMap fun j ↦
      (dimerBellCycleRows a (k - j)).map fun r ↦ ((j + 1) :: r.1, (a : ℚ) / (k + 1) * r.2)
termination_by n => n

/-- The rows always use positive cycles of exactly the requested total
degree. -/
theorem dimerBellCycleRows_valid (a k : ℕ) (r : List ℕ × ℚ)
    (hr : r ∈ dimerBellCycleRows a k) : r.1.sum = k ∧ ∀ j ∈ r.1, 0 < j := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    cases k with
    | zero =>
      rw [dimerBellCycleRows] at hr
      rcases List.mem_singleton.mp hr with rfl
      simp
    | succ k =>
      rw [dimerBellCycleRows] at hr
      obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have hj' := List.mem_range.mp hj
      obtain ⟨hsum, hpos⟩ := ih (k - j) (by omega) s hs
      refine ⟨?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | htail
        · omega
        · exact hpos i htail

private theorem weightedGammaMoment_zero (a : ℕ) {m : ℕ} (w : Fin m → ℝ) :
    weightedGammaMoment a w 0 = 1 := by
  induction m with
  | zero => simp [weightedGammaMoment]
  | succ m ih =>
    rw [weightedGammaMoment]
    simp [ih]

private theorem dimerBell_list_sum_flatMap {α β : Type*} (xs : List α)
    (f : α → List β) (g : β → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map fun j ↦ ((f j).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem dimerBell_list_sum_mul {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map fun t ↦ c * f t).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-- The analytic exponential generating coefficient is exactly the
finite cycle expansion. -/
theorem weightedGammaMoment_eq_dimerBellCycleRows {a : ℕ} (ha : 0 < a) {m : ℕ} (w : Fin m → ℝ) (k : ℕ) :
    weightedGammaMoment a w k / k.factorial =
      ((dimerBellCycleRows a k).map (fun r ↦ (r.2 : ℝ) *
        (r.1.map (fun j ↦ ∑ i, w i ^ j)).prod)).sum := by
  let P (j : ℕ) := ∑ i, w i ^ j
  let M (k : ℕ) := weightedGammaMoment a w k / (k.factorial : ℝ)
  let f (r : List ℕ × ℚ) := (r.2 : ℝ) * (r.1.map P).prod
  change M k = ((dimerBellCycleRows a k).map f).sum
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [M, weightedGammaMoment_zero, dimerBellCycleRows, f]
    | succ k =>
      have h₀ : (k : ℝ) + 1 ≠ 0 := by positivity
      have hRec := weightedGammaMoment_powerSum_recurrence ha w k
      change M (k+1) * ((k : ℝ) + 1) = (a : ℝ) * ∑ j ∈ Finset.range (k+1), P (j+1) * M (k-j) at hRec
      have hWeighted : M (k + 1) = ∑ j ∈ Finset.range (k + 1),
          (a : ℝ) / ((k : ℝ) + 1) * (P (j + 1) * M (k - j)) := by
        rw [(eq_div_iff h₀).mpr hRec, ← Finset.mul_sum]
        ring
      rw [hWeighted, dimerBellCycleRows, dimerBell_list_sum_flatMap,
        ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih (k - j) (by omega), List.map_map]
      have hEq (r : List ℕ × ℚ) :
          f ((j + 1) :: r.1, (a : ℚ) / (k + 1) * r.2) =
            ((a : ℝ) / ((k : ℝ) + 1) * P (j + 1)) * f r := by
        unfold f
        push_cast
        simp only [List.map_cons, List.prod_cons]
        ring
      change (a : ℝ) / ((k : ℝ) + 1) *
          (P (j + 1) * ((dimerBellCycleRows a (k - j)).map f).sum) =
        ((dimerBellCycleRows a (k - j)).map
          (fun r ↦ f ((j + 1) :: r.1, (a : ℚ) / (k + 1) * r.2))).sum
      simp only [hEq, dimerBell_list_sum_mul, mul_assoc]

#print axioms weightedGammaMoment_eq_dimerBellCycleRows

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
