import PEPSProofs.ReadoutDeletionEightDimerCertificate
import QICLean.Representation.PartitionCount
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-! The executable dimer partition list enumerates the padded
partitions once each. -/

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private theorem partitionList_sum_bound (xs : List ℕ) (m : ℕ) (h : ∀ x ∈ xs, x ≤ m) :
    xs.sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Membership in the recursive partition list is the padded,
decreasing partition condition with a bound on its first row. -/
theorem mem_partitions {r n u : ℕ} {xs : List ℕ} :
    xs ∈ partitions r n u ↔
      xs.length = r ∧ xs.sum = n ∧ xs.Pairwise (· ≥ ·) ∧ ∀ x ∈ xs, x ≤ u := by
  induction r generalizing n u xs with
  | zero =>
    cases xs <;> simp [partitions, eq_comm]
  | succ r ih =>
    cases xs with
    | nil =>
      simp only [partitions, List.mem_flatMap, List.mem_range, List.length_nil, Nat.zero_ne_add_one,
        false_and]
      constructor
      · rintro ⟨x, _, hx⟩
        split at hx <;> simp at hx
      · exact False.elim
    | cons a more =>
      simp only [partitions, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, List.length_cons,
        Nat.add_right_cancel_iff, List.sum_cons, List.pairwise_cons, List.mem_cons]
      constructor
      · rintro ⟨x, hx, hxs⟩
        split at hxs
        · rename_i hRange
          obtain ⟨tail, ht, hEq⟩ := List.mem_map.mp hxs
          obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
          obtain ⟨hLen, hSum, hSorted, hBound⟩ := ih.mp ht
          have ha := (le_min_iff.mp hx)
          exact ⟨hLen, by omega, ⟨hBound, hSorted⟩, fun y hy ↦ by
            rcases hy with rfl | hm
            · exact ha.2
            · exact (hBound _ hm).trans ha.2⟩
        · simp at hxs
      · rintro ⟨hLen, hSum, ⟨hBound, hSorted⟩, hUpper⟩
        have hn : n - a = more.sum := by omega
        have hRange : n - a ≤ r * a := by
          rw [hn, ← hLen]
          exact partitionList_sum_bound more a hBound
        refine ⟨a, le_min (by omega) (hUpper a (Or.inl rfl)), ?_⟩
        rw [ite_eq_left hRange]
        exact List.mem_map.mpr ⟨more, ih.mpr ⟨hLen, hn.symm, hSorted, hBound⟩, rfl⟩

/-- The recursive partition list has no duplicate shapes. -/
theorem nodup_partitions (r n u : ℕ) : (partitions r n u).Nodup := by
  induction r generalizing n u with
  | zero =>
    simp only [partitions]
    split <;> simp
  | succ r ih =>
    simp only [partitions]
    apply List.nodup_flatMap.mpr
    constructor
    · intro a _
      split
      · apply List.Nodup.map (f := (a :: ·)) (fun _ _ h ↦ (List.cons.inj h).2) (ih _ _)
      · simp
    · apply List.nodup_range.imp
      intro a b hne xs ha hb
      change xs ∈ (if n - a ≤ r * a then (partitions r (n - a) a).map (a :: ·) else []) at ha
      change xs ∈ (if n - b ≤ r * b then (partitions r (n - b) b).map (b :: ·) else []) at hb
      split at ha <;> split at hb
      · obtain ⟨p, _, hp⟩ := List.mem_map.mp ha
        obtain ⟨q, _, hq⟩ := List.mem_map.mp hb
        exact hne (List.cons.inj (hp.trans hq.symm)).1
      all_goals simp_all

/-- The executable list and QICLean's padded-partition finset
represent the same partitions when evaluated with the default cap. -/
theorem ofFn_mem_partitions {r n : ℕ} (p : Fin r → ℕ) :
    List.ofFn p ∈ partitions r n n ↔ p ∈ Partition.padded r n := by
  rw [mem_partitions, Partition.mem_padded, List.length_ofFn, List.sum_ofFn, List.pairwise_ofFn]
  constructor
  · rintro ⟨_, hSum, hOrd, _⟩
    exact ⟨fun _ _ hij ↦ (lt_or_eq_of_le hij).elim (fun h ↦ hOrd h) (fun h ↦ by simp [h]), hSum⟩
  · rintro ⟨hOrd, hSum⟩
    refine ⟨rfl, hSum, fun {_ _} hij ↦ hOrd hij.le, fun x hx ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [← hSum]
    exact Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end PEPSProofs.ReadoutBorn.EightDimerCertificate
