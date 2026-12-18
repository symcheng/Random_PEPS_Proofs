import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache
import PEPSProofs.CheckerboardDimerBellSort

/-! Sort and compact each Bell step so the exact finite updates can be checked
individually with the kernel evaluator. -/

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private abbrev BellRow := List ℕ × ℚ

private def bellKeyCode (key : List ℕ) : ℕ :=
  key.foldl (fun h v ↦ 18 * h + v + 1) 0

private def mergeSortedBellEntry (r : BellRow) : List BellRow → List BellRow
  | [] => [r]
  | s :: ss => if r.1 = s.1 then (s.1, r.2 + s.2) :: ss else r :: s :: ss

private def mergeSortedBellEntries (rows : List BellRow) : List BellRow :=
  (rows.mergeSort (fun x y ↦ decide (bellKeyCode x.1 ≤ bellKeyCode y.1))).foldr mergeSortedBellEntry []

private def bellPrepend (a k j : ℕ) (r : BellRow) : BellRow :=
  (dimerReducedCycleKey ((j + 1) :: r.1), (a : ℚ) / (k + 1) * r.2)

/-- The Bell rows grouped by sorting at each degree. -/
def dimerFastBellRows (a : ℕ) : ℕ → List BellRow
  | 0 => [([], 1)]
  | k + 1 => mergeSortedBellEntries ((List.range (k + 1)).flatMap fun j ↦
      (dimerFastBellRows a (k - j)).map (bellPrepend a k j))
termination_by n => n

private def bellWeightedSum (rows : List BellRow) (F : List ℕ → ℚ) : ℚ :=
  (rows.map (fun r ↦ r.2 * F r.1)).sum

private theorem mergeSortedBellEntry_eval (r : BellRow) (rows : List BellRow)
    (F : List ℕ → ℚ) :
    bellWeightedSum (mergeSortedBellEntry r rows) F =
      r.2 * F r.1 + bellWeightedSum rows F := by
  cases rows with
  | nil => simp [mergeSortedBellEntry, bellWeightedSum]
  | cons s ss =>
    by_cases h : r.1 = s.1
    · simp [mergeSortedBellEntry, h, bellWeightedSum, add_mul, add_assoc]
    · simp [mergeSortedBellEntry, h, bellWeightedSum]

private theorem mergeSortedBellFold_eval (rows : List BellRow) (F : List ℕ → ℚ) :
    bellWeightedSum (rows.foldr mergeSortedBellEntry []) F = bellWeightedSum rows F := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change bellWeightedSum (mergeSortedBellEntry r (rs.foldr mergeSortedBellEntry [])) F =
      r.2 * F r.1 + bellWeightedSum rs F
    rw [mergeSortedBellEntry_eval, ih]

private theorem mergeSortedBellEntries_eval (rows : List BellRow) (F : List ℕ → ℚ) :
    bellWeightedSum (mergeSortedBellEntries rows) F = bellWeightedSum rows F := by
  unfold mergeSortedBellEntries
  rw [mergeSortedBellFold_eval]
  exact ((List.mergeSort_perm rows _).map (fun r ↦ r.2 * F r.1)).sum_eq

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
theorem dimerFastBellRows_eval (a k : ℕ) (F : List ℕ → ℚ) :
    bellWeightedSum (dimerFastBellRows a k) F =
      bellWeightedSum (dimerBellCycleRows a k) (fun xs ↦ F (dimerReducedCycleKey xs)) := by
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    cases k with
    | zero =>
      rw [dimerFastBellRows, dimerBellCycleRows]
      simp [bellWeightedSum, dimerReducedCycleKey]
    | succ k =>
      rw [dimerFastBellRows, dimerBellCycleRows, mergeSortedBellEntries_eval, bellWeightedSum_flatMap,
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

/-- Exact rational Bell table with sorted keys and cached character values. -/
def dimerFastCachedBellTable (a D b K c k : ℕ) : ℚ :=
  bellWeightedSum (dimerFastBellRows a k)
    (fun key ↦ dimerCachedTraceTable D b key * dimerCachedTraceTable K c key)

/-- The compact evaluator computes the same rational Gaussian moment
table as the original spectral averaging proof. -/
theorem dimerFastCachedBellTable_eq {D b K c : ℕ} (hD : 0 < D) (hDb : D ≤ b)
    (hK : 0 < K) (hKc : K ≤ c) (a k : ℕ) :
    dimerFastCachedBellTable a D b K c k = dimerAveragedBellTable a D b K c k := by
  rw [dimerFastCachedBellTable, dimerFastBellRows_eval]
  unfold dimerAveragedBellTable bellWeightedSum
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid a k r hr).2
  dsimp only
  rw [dimerCachedTraceTable_eq, dimerCachedTraceTable_eq, dimerWishartTraceTable_reduced_eq hD hDb r.1 hp,
    dimerWishartTraceTable_reduced_eq hK hKc r.1 hp, mul_assoc]

/-- A single compact Bell update fed by an independently supplied
table for the smaller degrees. -/
def dimerFastBellStep (a k : ℕ) (previous : ℕ → List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  mergeSortedBellEntries ((List.range (k + 1)).flatMap fun j ↦
    (previous (k - j)).map (bellPrepend a k j))

/-- It suffices to check one finite update per degree when verifying
a proposed table of compact Bell rows. -/
theorem dimerFastBellRows_eq_step_of (a k : ℕ) (previous : ℕ → List (List ℕ × ℚ))
    (hp : ∀ j ≤ k, dimerFastBellRows a j = previous j) :
    dimerFastBellRows a (k + 1) = dimerFastBellStep a k previous := by
  rw [dimerFastBellRows, dimerFastBellStep]
  congr 1
  refine List.flatMap_congr ?_
  intro j _
  rw [hp (k - j) (Nat.sub_le ..)]

#print axioms dimerFastBellRows_eq_step_of
#print axioms dimerFastBellRows_eval
#print axioms dimerFastCachedBellTable_eq

private def kernelBellPrepend (a k j : ℕ) (r : BellRow) : BellRow :=
  ((((j + 1) :: r.1).filter (fun x ↦ x != 1)).insertionSort (· ≥ ·),
    (a : ℚ) / (k + 1) * r.2)

private theorem kernelBellPrepend_eq (a k j : ℕ) :
    kernelBellPrepend a k j = bellPrepend a k j := by
  funext r
  unfold kernelBellPrepend bellPrepend dimerReducedCycleKey
  rw [← List.mergeSort_eq_insertionSort]

/-- A single step with structurally bounded sorting for large kernel checks. -/
def dimerKernelBellStep (a k : ℕ) (previous : ℕ → List BellRow) : List BellRow :=
  let rows := (List.range (k + 1)).flatMap fun j ↦
    (previous (k - j)).map (kernelBellPrepend a k j)
  (bellSort (fun x y ↦ decide (bellKeyCode x.1 ≤ bellKeyCode y.1)) rows.length rows).foldr
    mergeSortedBellEntry []

theorem dimerKernelBellStep_eq (a k : ℕ) (previous : ℕ → List BellRow) :
    dimerKernelBellStep a k previous = dimerFastBellStep a k previous := by
  simp only [dimerKernelBellStep, kernelBellPrepend_eq, bellSort_eq _ _ _ le_rfl]
  rfl

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
