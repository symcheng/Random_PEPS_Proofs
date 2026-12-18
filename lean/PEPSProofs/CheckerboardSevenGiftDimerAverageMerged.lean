import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

/-! Collect the equal Bell cycle keys at every recursive step.
This avoids enumerating all ordered compositions at degree sixteen. -/

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private abbrev BellRow := List ℕ × ℚ

private def mergeBellEntry (r : BellRow) : List BellRow → List BellRow
  | [] => [r]
  | s :: ss => if r.1 = s.1 then (s.1, s.2 + r.2) :: ss else s :: mergeBellEntry r ss

private def mergeBellEntries (rows : List BellRow) : List BellRow :=
  rows.foldr mergeBellEntry []

private def bellPrepend (a k j : ℕ) (r : BellRow) : BellRow :=
  (dimerReducedCycleKey ((j + 1) :: r.1), (a : ℚ) / (k + 1) * r.2)

/-- The grouped Bell rows, obtained by compacting the keys after each
degree instead of expanding all ordered compositions. -/
def dimerMergedBellRows (a : ℕ) : ℕ → List BellRow
  | 0 => [([], 1)]
  | k + 1 => mergeBellEntries ((List.range (k + 1)).flatMap fun j ↦
      (dimerMergedBellRows a (k - j)).map (bellPrepend a k j))
termination_by n => n

private def bellWeightedSum (rows : List BellRow) (F : List ℕ → ℚ) : ℚ :=
  (rows.map (fun r ↦ r.2 * F r.1)).sum

private theorem mergeBellEntry_eval (r : BellRow) (rows : List BellRow) (F : List ℕ → ℚ) :
    bellWeightedSum (mergeBellEntry r rows) F = r.2 * F r.1 + bellWeightedSum rows F := by
  induction rows with
  | nil => simp [mergeBellEntry, bellWeightedSum]
  | cons s ss ih =>
    by_cases h : r.1 = s.1
    · simp [mergeBellEntry, h, bellWeightedSum]
      ring
    · simp only [mergeBellEntry, ite_eq_right h, bellWeightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

private theorem mergeBellEntries_eval (rows : List BellRow) (F : List ℕ → ℚ) :
    bellWeightedSum (mergeBellEntries rows) F = bellWeightedSum rows F := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change bellWeightedSum (mergeBellEntry r (mergeBellEntries rs)) F =
      r.2 * F r.1 + bellWeightedSum rs F
    rw [mergeBellEntry_eval, ih]

private theorem bellWeightedSum_flatMap {T : Type*} (xs : List T) (f : T → List BellRow) (F : List ℕ → ℚ) :
    bellWeightedSum (xs.flatMap f) F = (xs.map fun j ↦ bellWeightedSum (f j) F).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    unfold bellWeightedSum at ih ⊢
    rw [List.map_append, List.sum_append, ih]

private theorem dimerReducedCycleKey_cons (j : ℕ) (xs : List ℕ) :
    dimerReducedCycleKey (j :: dimerReducedCycleKey xs) = dimerReducedCycleKey (j :: xs) := by
  let f : ℕ → Bool := fun x ↦ x != 1
  let le : ℕ → ℕ → Bool := fun x y ↦ decide (y ≤ x)
  have h := ((List.mergeSort_perm (xs.filter f) le).cons j).filter f
  have hFilter : (j :: xs.filter f).filter f = (j :: xs).filter f := by
    simp only [List.filter_cons, List.filter_filter, Bool.and_self]
  rw [hFilter] at h
  have hSorted (ys : List ℕ) :
      (ys.mergeSort le).Pairwise (fun x y ↦ le x y = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc ↦ by
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      omega) (fun a b ↦ by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega) ys
  change ((j :: (xs.filter f).mergeSort le).filter f).mergeSort le =
    ((j :: xs).filter f).mergeSort le
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba ↦ by
      simp only [le, decide_eq_true_eq] at hab hba
      omega) (hSorted _) (hSorted _)
    ((List.mergeSort_perm _ le).trans (h.trans (List.mergeSort_perm _ le).symm))

/-- Compaction during the recurrence gives exactly the weight of the
original finite Bell cycle expansion against any table of key values. -/
theorem dimerMergedBellRows_eval (a k : ℕ) (F : List ℕ → ℚ) :
    bellWeightedSum (dimerMergedBellRows a k) F =
      bellWeightedSum (dimerBellCycleRows a k) (fun xs ↦ F (dimerReducedCycleKey xs)) := by
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    cases k with
    | zero =>
      rw [dimerMergedBellRows, dimerBellCycleRows]
      simp [bellWeightedSum, dimerReducedCycleKey]
    | succ k =>
      rw [dimerMergedBellRows, dimerBellCycleRows, mergeBellEntries_eval, bellWeightedSum_flatMap,
        bellWeightedSum_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      let G (xs : List ℕ) := F (dimerReducedCycleKey ((j + 1) :: xs))
      have hL (l : List BellRow) :
          bellWeightedSum (l.map (bellPrepend a k j)) F =
            ((a : ℚ) / (k + 1)) * bellWeightedSum l G := by
        unfold bellWeightedSum
        rw [List.map_map]
        change (l.map (fun r ↦ (((a : ℚ) / (k + 1)) * r.2) * G r.1)).sum = _
        simp only [mul_assoc, List.sum_map_mul_left]
      rw [hL, ih (k - j) (by omega) G]
      unfold bellWeightedSum
      rw [List.map_map]
      change ((a : ℚ) / (k + 1)) * ((dimerBellCycleRows a (k - j)).map
        (fun r ↦ r.2 * F (dimerReducedCycleKey ((j + 1) :: dimerReducedCycleKey r.1)))).sum =
          ((dimerBellCycleRows a (k - j)).map
            (fun r ↦ (((a : ℚ) / (k + 1)) * r.2) * F (dimerReducedCycleKey ((j + 1) :: r.1)))).sum
      simp only [dimerReducedCycleKey_cons, mul_assoc, List.sum_map_mul_left]

/-- Optimized exact rational Bell table with both the compact degree
recursion and the cached character computation. -/
def dimerMergedCachedBellTable (a D b K c k : ℕ) : ℚ :=
  bellWeightedSum (dimerMergedBellRows a k)
    (fun key ↦ dimerCachedTraceTable D b key * dimerCachedTraceTable K c key)

/-- The compact evaluator computes the same rational Gaussian moment
table as the original spectral averaging proof. -/
theorem dimerMergedCachedBellTable_eq {D b K c : ℕ} (hD : 0 < D) (hDb : D ≤ b)
    (hK : 0 < K) (hKc : K ≤ c) (a k : ℕ) :
    dimerMergedCachedBellTable a D b K c k = dimerAveragedBellTable a D b K c k := by
  rw [dimerMergedCachedBellTable, dimerMergedBellRows_eval]
  unfold dimerAveragedBellTable bellWeightedSum
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid a k r hr).2
  dsimp only
  rw [dimerCachedTraceTable_eq, dimerCachedTraceTable_eq, dimerWishartTraceTable_reduced_eq hD hDb r.1 hp,
    dimerWishartTraceTable_reduced_eq hK hKc r.1 hp, mul_assoc]

private def dimerMergedBellMemo (a : ℕ) : ℕ → Array (List BellRow)
  | 0 => #[[([], 1)]]
  | k + 1 =>
    let earlier := dimerMergedBellMemo a k
    earlier.push (mergeBellEntries ((List.range (k + 1)).flatMap fun j ↦
      ((earlier[k - j]?).getD []).map (bellPrepend a k j)))

private theorem dimerMergedBellMemo_size (a k : ℕ) : (dimerMergedBellMemo a k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dimerMergedBellMemo, ih]

private theorem dimerMergedBellMemo_get_eq (a k j : ℕ) (hj : j ≤ k) :
    ((dimerMergedBellMemo a k)[j]?).getD [] = dimerMergedBellRows a j := by
  induction k using Nat.rec generalizing j with
  | zero =>
    have h : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [dimerMergedBellMemo, dimerMergedBellRows]
    rfl
  | succ k ih =>
    have hs := dimerMergedBellMemo_size a k
    by_cases h : j = k + 1
    · subst j
      rw [dimerMergedBellMemo, Array.getElem?_push, ite_eq_left hs.symm, Option.getD_some,
        dimerMergedBellRows]
      congr 1
      refine List.flatMap_congr ?_
      intro i _
      rw [ih (k - i) (Nat.sub_le ..)]
    · rw [dimerMergedBellMemo, Array.getElem?_push, ite_eq_right (by omega)]
      exact ih j (by omega)

/-- Each grouped Bell degree is evaluated once. This is useful for
checking the higher exact moment rows in the kernel. -/
def dimerMemoizedBellRows (a k : ℕ) : List (List ℕ × ℚ) :=
  ((dimerMergedBellMemo a k)[k]?).getD []

theorem dimerMemoizedBellRows_eq (a k : ℕ) : dimerMemoizedBellRows a k = dimerMergedBellRows a k :=
  dimerMergedBellMemo_get_eq a k k le_rfl

/-- A single compact Bell update fed by an independently supplied
table for the smaller degrees. -/
def dimerMergedBellStep (a k : ℕ) (previous : ℕ → List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  mergeBellEntries ((List.range (k + 1)).flatMap fun j ↦
    (previous (k - j)).map (bellPrepend a k j))

/-- It suffices to check one finite update per degree when verifying
a proposed table of compact Bell rows. -/
theorem dimerMergedBellRows_eq_step_of (a k : ℕ) (previous : ℕ → List (List ℕ × ℚ))
    (hp : ∀ j ≤ k, dimerMergedBellRows a j = previous j) :
    dimerMergedBellRows a (k + 1) = dimerMergedBellStep a k previous := by
  rw [dimerMergedBellRows, dimerMergedBellStep]
  congr 1
  refine List.flatMap_congr ?_
  intro j _
  rw [hp (k - j) (Nat.sub_le ..)]

#print axioms dimerMergedBellRows_eq_step_of

#print axioms dimerMemoizedBellRows_eq

#print axioms dimerMergedBellRows_eval
#print axioms dimerMergedCachedBellTable_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
