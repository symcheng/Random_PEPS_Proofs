import PEPSProofs.ReadoutContourCountFiniteDLongAutomaton

/-! A finite integer checker for tail certificates. Both transition
legality and all row inequalities are checked from the supplied data. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

structure ContourMemoryData (n : ℕ) where
  start : Fin n
  memory : Fin n → List (Fin 3)
  next : Fin n → Fin 3 → Option (Fin n)
  returnWord : Fin n → Fin 3 → List (Fin 3)
  weight : Fin n → ℕ
  numerator : ℕ
  denominator : ℕ

namespace ContourMemoryData

variable {n : ℕ} (data : ContourMemoryData n)

def checkTransition (s : Fin n) (a : Fin 3) : Bool :=
  let longer := data.memory s ++ [a]
  match data.next s a with
  | some t => (data.memory t).isSuffixOf longer
  | none =>
    let u := data.returnWord s a
    decide (u ≠ []) && decide (completionDisplacement 0 u = 0) && decide (u.IsInfix longer)

def checkRow (s : Fin n) : Bool :=
  ((List.finRange 3).all (data.checkTransition s)) && decide (1 ≤ data.weight s) &&
    decide (data.denominator * (∑ a : Fin 3, (data.next s a).elim 0 data.weight) ≤
      data.numerator * data.weight s)

def check : Bool := decide (data.memory data.start = []) && decide (0 < data.denominator) &&
  (List.finRange n).all data.checkRow

private theorem checked (h : data.check = true) : data.memory data.start = [] ∧ 0 < data.denominator ∧
    (List.finRange n).all data.checkRow = true := by
  simpa [check, and_assoc] using h

private theorem checked_row (h : data.check = true) (s : Fin n) :
    ((List.finRange 3).all (data.checkTransition s)) = true ∧ 1 ≤ data.weight s ∧
      data.denominator * (∑ a : Fin 3, (data.next s a).elim 0 data.weight) ≤ data.numerator * data.weight s := by
  have hRow := List.all_eq_true.mp (data.checked h).2.2 s (List.mem_finRange s)
  simpa [checkRow, and_assoc] using hRow

/-- From an accepted data table, obtain an automaton whose rejection
rules have kernel-checked witnesses. -/
def toAutomaton (h : data.check = true) : ContourMemoryAutomaton (Fin n) where
  start := data.start
  memory := data.memory
  next := data.next
  start_empty := (data.checked h).1
  keep_suffix := by
    intro s a t ha
    have ht := List.all_eq_true.mp (data.checked_row h s).1 a (List.mem_finRange a)
    simpa [checkTransition, ha] using ht
  reject_return := by
    intro s a ha
    have ht := List.all_eq_true.mp (data.checked_row h s).1 a (List.mem_finRange a)
    exact ⟨data.returnWord s a, by simpa [checkTransition, ha, and_assoc] using ht⟩

theorem rate_nonnegative : 0 ≤ (data.numerator : ℝ) / data.denominator := by positivity

theorem weight_ge_one_of_check (h : data.check = true) (s : Fin n) : 1 ≤ (data.weight s : ℝ) := by
  exact_mod_cast (data.checked_row h s).2.1

theorem row_le_of_check (h : data.check = true) (s : Fin n) :
    (∑ a : Fin 3, ((data.toAutomaton h).next s a).elim (0 : ℝ) (fun t ↦ (data.weight t : ℝ))) ≤
      ((data.numerator : ℝ) / data.denominator) * (data.weight s : ℝ) := by
  have hd : (0 : ℝ) < data.denominator := by
    exact_mod_cast (data.checked h).2.1
  have hW (a : Fin 3) : ((data.toAutomaton h).next s a).elim (0 : ℝ) (fun t ↦ (data.weight t : ℝ)) =
      (↑((data.next s a).elim (0 : ℕ) data.weight) : ℝ) := by
    change (data.next s a).elim (0 : ℝ) _ = _
    cases data.next s a <;> simp
  simp only [hW, ← Nat.cast_sum]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ (data.denominator : ℝ)]
  exact_mod_cast (data.checked_row h s).2.2

theorem coefficient_le_of_check (h : data.check = true) (k : ℕ) :
    (elementaryPolygonCount k : ℝ) ≤
      (data.weight data.start : ℝ) * ((data.numerator : ℝ) / data.denominator) ^ (2 * k + 2) :=
  (data.toAutomaton h).elementaryPolygonCount_le_of_row_potential (fun s ↦ (data.weight s : ℝ))
    data.rate_nonnegative (data.weight_ge_one_of_check h) (data.row_le_of_check h) k

/-- Bound the contour series using an arbitrary exact prefix and the
geometric tail from a checked memory table. -/
theorem polygonSeries_prefix_tail_of_check (h : data.check = true) {z : ℝ} (hz : 0 ≤ z)
    (hRate : ((data.numerator : ℝ) / data.denominator) * z < 1) (K : ℕ) :
    let rate := (data.numerator : ℝ) / data.denominator
    let base := (rate * z) ^ 2
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range K, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        (data.weight data.start : ℝ) * rate ^ 2 * z ^ 4 * base ^ K / (1 - base) := by
  let rate := (data.numerator : ℝ) / data.denominator
  let base := (rate * z) ^ 2
  let amp := (data.weight data.start : ℝ) * rate ^ 2 * z ^ 4
  let a (k : ℕ) := (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  have h₀ : 0 ≤ rate * z := by dsimp only [rate]; positivity
  have hBase₀ : 0 ≤ base := sq_nonneg _
  have hBase : base < 1 := by
    dsimp only [base]
    simpa only [one_pow] using pow_lt_pow_left₀ hRate h₀ (show 2 ≠ 0 by decide)
  have hDominates (k : ℕ) : a k ≤ amp * base ^ k := by
    calc
      _ ≤ (data.weight data.start : ℝ) * rate ^ (2 * k + 2) * z ^ (2 * k + 4) :=
        mul_le_mul_of_nonneg_right (data.coefficient_le_of_check h k) (pow_nonneg hz _)
      _ = _ := by
        dsimp only [amp, base]
        rw [pow_add rate, pow_add z, pow_mul rate, pow_mul z, mul_pow, mul_pow]
        ring
  have hSummable : Summable a := Summable.of_nonneg_of_le (fun k ↦ by dsimp only [a]; positivity) hDominates
    ((summable_geometric_of_lt_one hBase₀ hBase).mul_left amp)
  refine ⟨hSummable, ?_⟩
  have hTail (k : ℕ) : a (k + K) ≤ (amp * base ^ K) * base ^ k := by
    exact (hDominates (k + K)).trans_eq (by rw [pow_add]; ring)
  have hSumTail := ((summable_nat_add_iff K).mpr hSummable).tsum_le_tsum hTail
    ((summable_geometric_of_lt_one hBase₀ hBase).mul_left (amp * base ^ K))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hBase₀ hBase, ← div_eq_mul_inv] at hSumTail
  change (∑' k, a k) ≤ (∑ k ∈ Finset.range K, a k) + amp * base ^ K / (1 - base)
  rw [← hSummable.sum_add_tsum_nat_add K]
  exact add_le_add_right hSumTail _

end ContourMemoryData

end PEPSProofs.ReadoutBorn
