import Mathlib.Data.List.Sort

/-! The usual stable List.mergeSort uses well-founded recursion. A structural
bound on the same steps allows reduction by the kernel on finite data. -/

namespace PEPSProofs.ReadoutBorn

variable {α : Type*}

private def bellMerge (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: bellMerge le n xs (y :: ys)
    else y :: bellMerge le n (x :: xs) ys

private theorem bellMerge_eq (le : α → α → Bool) (n : ℕ) (xs ys : List α)
    (h : xs.length + ys.length ≤ n) :
    bellMerge le n xs ys = List.merge xs ys le := by
  induction n generalizing xs ys with
  | zero =>
    simp only [Nat.le_zero, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at h
    simp [h, bellMerge]
  | succ n ih =>
    cases xs with
    | nil => simp [bellMerge]
    | cons x xs =>
      cases ys with
      | nil => simp [bellMerge]
      | cons y ys =>
        rw [bellMerge, List.merge]
        simp only [List.length_cons] at h
        split
        · rw [ih _ _ (by simp only [List.length_cons]; omega)]
        · rw [ih _ _ (by simp only [List.length_cons]; omega)]

open List.MergeSort.Internal in
def bellSort (le : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, a :: b :: xs =>
    let halves := splitInTwo ⟨a :: b :: xs, rfl⟩
    bellMerge le (xs.length + 2) (bellSort le n halves.1) (bellSort le n halves.2)

open List.MergeSort.Internal in
theorem bellSort_eq (le : α → α → Bool) (n : ℕ) (xs : List α) (h : xs.length ≤ n) :
    bellSort le n xs = xs.mergeSort le := by
  induction n generalizing xs with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h
    simp [h, bellSort]
  | succ n ih =>
    match xs with
    | [] => simp [bellSort]
    | [a] => simp [bellSort]
    | a :: b :: xs =>
      let lr := splitInTwo ⟨a :: b :: xs, rfl⟩
      have hl := lr.1.2
      have hr := lr.2.2
      simp only [List.length_cons] at h hl hr
      rw [bellSort, List.mergeSort]
      change bellMerge le (xs.length + 2) (bellSort le n lr.1) (bellSort le n lr.2) =
        List.merge (lr.1.val.mergeSort le) (lr.2.val.mergeSort le) le
      rw [ih _ (by omega), ih _ (by omega), bellMerge_eq]
      rw [(List.mergeSort_perm _ _).length_eq, (List.mergeSort_perm _ _).length_eq]
      omega

end PEPSProofs.ReadoutBorn
