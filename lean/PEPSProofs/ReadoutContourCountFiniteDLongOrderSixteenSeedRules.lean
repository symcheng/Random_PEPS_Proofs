import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenTable

/-! Recover the mathematical seed conditions from checked ranges of the
raw transition and quotient count tables. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate

open LongRateCertificate

private theorem rawRow_of_checked (h : checkedSpan rawRowCheck 0 rawStates = true) (s : Fin rawStates) :
    ((List.finRange 3).all (baseData.checkTransition s)) = true ∧
      (projectedSuccessors baseData.next project s).Perm (projectedSuccessors countNext id (project s)) := by
  have hRow := checkedSpan_at h (Nat.zero_le s.val) (by simpa only [Nat.zero_add] using s.isLt)
  have hs : stateAt s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  simpa only [rawRowCheck, hs, Bool.and_eq_true, decide_eq_true_eq] using hRow

theorem baseData_checked_of_span (h : checkedSpan rawRowCheck 0 rawStates = true) :
    baseData.check = true := by
  have hStart : baseData.memory baseData.start = [] := by decide +kernel
  have hRows : (List.finRange rawStates).all baseData.checkRow = true := by
    refine List.all_eq_true.mpr fun s _ ↦ ?_
    have hSum : (∑ a : Fin 3, (baseData.next s a).elim 0 (fun _ ↦ (1 : ℕ))) ≤ 3 := by
      calc
        _ ≤ ∑ _a : Fin 3, (1 : ℕ) := Finset.sum_le_sum fun a _ ↦ by
          cases baseData.next s a <;> simp
        _ = _ := by simp
    have hRow := (rawRow_of_checked h s).1
    unfold ContourMemoryData.checkRow
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hRow, le_rfl⟩, ?_⟩
    change 1 * (∑ a : Fin 3, (baseData.next s a).elim 0 (fun _ ↦ (1 : ℕ))) ≤ 3 * 1
    simpa only [one_mul, mul_one] using hSum
  simpa only [ContourMemoryData.check, Bool.and_eq_true, decide_eq_true_eq] using
    (show (baseData.memory baseData.start = [] ∧ 0 < baseData.denominator) ∧
      (List.finRange rawStates).all baseData.checkRow = true from
      ⟨⟨hStart, by decide⟩, hRows⟩)

private theorem quotientSeed_at (h : checkedSpan seedRowCheck 0 (countStates * 23) = true)
    (k : ℕ) (hk : k ≤ 22) (s : Fin countStates) :
    match k with
    | 0 => seedRows 0 s = 1
    | q + 1 => seedRows (q + 1) s = countRowSum q s ∧
        (q = 21 → 25000 * countRowSum 22 s ≤ 67347 * seedRows 22 s) := by
  let i := countStates * k + s.val
  have hd : 0 < countStates := by decide
  have hDiv : i / countStates = k := by
    dsimp only [i]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hState : countStateAt i = s := by
    apply Fin.ext
    change i % countStates = s.val
    dsimp only [i]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  have hi : i < 0 + countStates * 23 := by
    rw [Nat.zero_add]
    calc
      _ < countStates * k + countStates := Nat.add_lt_add_left s.isLt _
      _ = countStates * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ countStates * 23 := Nat.mul_le_mul_left _ (by omega)
  have hRow := checkedSpan_at h (Nat.zero_le i) hi
  simp only [seedRowCheck, hDiv, hState] at hRow
  cases k with
  | zero => exact of_decide_eq_true hRow
  | succ q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRow
    change seedRows (q + 1) s = countRowSum q s ∧
      (q = 21 → 25000 * countRowSum 22 s ≤ 67347 * seedRows 22 s)
    exact ⟨hRow.1, fun he ↦ of_decide_eq_true (by simpa only [he, ite_true] using hRow.2)⟩

private theorem quotientSeed_checked (h : checkedSpan seedRowCheck 0 (countStates * 23) = true) :
    checkContourCountPrefix countNext 22 seedRows = true := by
  unfold checkContourCountPrefix
  refine List.all_eq_true.mpr fun k hk ↦ List.all_eq_true.mpr fun s _ ↦ ?_
  have hK : k ≤ 22 := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  cases k with
  | zero => exact decide_eq_true (quotientSeed_at h 0 hK s)
  | succ q =>
    change decide (seedRows (q + 1) s = ∑ a : Fin 3, (countNext s a).elim 0 (seedRows q)) = true
    rw [← countRowSum_eq]
    exact decide_eq_true (quotientSeed_at h (q + 1) hK s).1

/-- The original contour-memory certificate follows from the legal
suffix table and the smaller quotient's exact seed count and rate rows. -/
theorem orderSixteen_checkedSeed_of_spans
    (hRaw : checkedSpan rawRowCheck 0 rawStates = true)
    (hSeed : checkedSpan seedRowCheck 0 (countStates * 23) = true) :
    baseData.checkSeed 22 (fun k s ↦ seedRows k (project s))
      (fun s ↦ seedWeight (project s)) 67347 25000 = true := by
  apply baseData.checkSeed_of_successorPerm countNext project (baseData_checked_of_span hRaw)
    (fun s ↦ (rawRow_of_checked hRaw s).2) (quotientSeed_checked hSeed) (by decide)
  intro s
  exact ⟨le_rfl, by
    change 25000 * (∑ a : Fin 3, (countNext s a).elim 0 (seedRows 22)) ≤ 67347 * seedRows 22 s
    rw [← countRowSum_eq]
    exact (quotientSeed_at hSeed 22 le_rfl s).2 rfl⟩

/-- Transport a checked range starting at zero to the corresponding
range in the original table. -/
theorem checkedSpan_shift (check : ℕ → Bool) (start count : ℕ)
    (h : checkedSpan (fun i ↦ check (start + i)) 0 count = true) :
    checkedSpan check start count = true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨hle, hlt⟩ := List.mem_range'_1.mp hi
  have h' := checkedSpan_at h (Nat.zero_le (i - start)) (by omega : i - start < 0 + count)
  simpa only [Nat.add_sub_of_le hle] using h'

theorem seedWeight_start_le :
    (seedWeight (project baseData.start) : ℝ) ≤ (1684 / 1000 : ℝ) * (67347 / 25000 : ℝ) ^ 22 := by
  have hWeight : seedWeight (project baseData.start) = 4948489737 := by decide +kernel
  rw [hWeight]
  have hRat : (4948489737 : ℚ) ≤ (1684 / 1000 : ℚ) * (67347 / 25000 : ℚ) ^ 22 := by decide +kernel
  have hReal := (Rat.cast_le (K := ℝ)).mpr hRat
  push_cast at hReal
  exact hReal

end PEPSProofs.ReadoutBorn.OrderSixteenRate
