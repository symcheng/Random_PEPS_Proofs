import PEPSProofs.CheckerboardDimerWickTrace

/-! Kernel-checkable trace tables. The search index is just a hint.
Every successful lookup tests the full list, and the check at each leaf
requires lower-degree references. No assumption on the supplied tree,
its ordering, or the range of its keys is needed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

/-- Put the smallest remaining power first, to minimize the number of splits. -/
def wickKey (rs : List ℕ) := (rs.filter fun j ↦ j != 1).insertionSort (· ≤ ·)

variable {D b : ℕ}

theorem wickKey_sum_le (rs : List ℕ) : (wickKey rs).sum ≤ rs.sum := by
  unfold wickKey
  rw [(List.perm_insertionSort _ _).sum_eq]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.filter_cons, List.sum_cons]
    split
    · rw [List.sum_cons]; omega
    · omega

private theorem wickTable_perm (hD : 0 < D) (hDb : D ≤ b) (rs : List ℕ)
    (hp : ∀ r ∈ rs, 0 < r) {ts : List ℕ} (ht : ts.Perm rs) :
    dimerWishartTraceTable D b ts = dimerWishartTraceTable D b rs := by
  have hq : ∀ r ∈ ts, 0 < r := fun r hr ↦ hp r (ht.mem_iff.mp hr)
  apply Rat.cast_injective (α := ℝ)
  rw [← (dimerWishartTraceTable_eq_ordered_integral hD hDb _ hq).2,
    ← (dimerWishartTraceTable_eq_ordered_integral hD hDb _ hp).2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (ht.map (fun j ↦ (normalizedGaussianWishart x ^ j).trace.re)).prod_eq

theorem wickKey_table (hD : 0 < D) (hDb : D ≤ b) (rs : List ℕ)
    (hp : ∀ r ∈ rs, 0 < r) :
    dimerWishartTraceTable D b (wickKey rs) = dimerWishartTraceTable D b rs := by
  have hq : ∀ r ∈ dimerReducedCycleKey rs, 0 < r := by
    intro r hr
    unfold dimerReducedCycleKey at hr
    exact hp r (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp hr)).1
  have ht : (wickKey rs).Perm (dimerReducedCycleKey rs) :=
    (List.perm_insertionSort _ _).trans (List.mergeSort_perm _ _).symm
  exact (wickTable_perm hD hDb _ hq ht).trans (dimerWishartTraceTable_reduced_eq hD hDb rs hp)

inductive WickTree where
  | leaf (key : List ℕ) (value : ℚ)
  | branch (pivot : ℕ) (left right : WickTree)

def WickTree.index (key : List ℕ) : ℕ :=
  key.foldl (fun z r ↦ 32 * z + r) 0

def WickTree.find (key : List ℕ) (n : ℕ) : WickTree → Option ℚ
  | .leaf rs q => if rs == key then some q else none
  | .branch pivot l r => if n < pivot then l.find key n else r.find key n

def WickTree.lookup (T : WickTree) (key : List ℕ) := T.find key (WickTree.index key)

def WickTree.all (test : List ℕ → ℚ → Bool) : WickTree → Bool
  | .leaf rs q => test rs q
  | .branch _ l r => l.all test && r.all test

theorem WickTree.of_find (test : List ℕ → ℚ → Bool) (T : WickTree) (ht : T.all test = true)
    (key : List ℕ) (n : ℕ) (q : ℚ) (he : T.find key n = some q) : test key q = true := by
  induction T with
  | leaf rs v =>
    simp [find] at he
    rcases he with ⟨rfl, rfl⟩
    exact ht
  | branch pivot l r ih jh =>
    rw [all, Bool.and_eq_true] at ht
    rw [find] at he
    split at he
    · exact ih ht.1 he
    · exact jh ht.2 he

def WickTree.weighted (T : WickTree) : List (ℕ × List ℕ) → Option ℚ
  | [] => some 0
  | p :: ps => do
    let v ← T.lookup (wickKey p.2)
    let s ← T.weighted ps
    return p.1 * v + s

theorem WickTree.weighted_eq (T : WickTree) (ps : List (ℕ × List ℕ)) (s : ℚ)
    (hs : T.weighted ps = some s) (f : List ℕ → ℚ)
    (h : ∀ p ∈ ps, ∀ v, T.lookup (wickKey p.2) = some v → v = f p.2) :
    s = (ps.map fun p ↦ (p.1 : ℚ) * f p.2).sum := by
  induction ps generalizing s with
  | nil => simpa [weighted] using hs.symm
  | cons p ps ih =>
    rw [weighted] at hs
    cases hv : T.lookup (wickKey p.2) with
    | none => simp [hv] at hs
    | some v =>
      cases ht : T.weighted ps with
      | none => simp [hv, ht] at hs
      | some t =>
        simp [hv, ht] at hs
        rw [← hs, h p (.head _) v hv, ih t ht (fun q hq ↦ h q (.tail _ hq))]
        rfl

def WickTree.check (D b : ℕ) (T : WickTree) : List ℕ → ℚ → Bool
  | [], q => q == 1
  | (k + 2) :: rs, q => rs.all (fun r ↦ decide (0 < r)) &&
      (T.weighted (wickChildren D b k rs) == some (((b * D + (k + 1 + rs.sum) : ℕ) : ℚ) * q))
  | _, _ => false

theorem wickTable_nil (hD : 0 < D) (hDb : D ≤ b) : dimerWishartTraceTable D b [] = 1 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← (dimerWishartTraceTable_eq_ordered_integral hD hDb [] (by simp)).2]
  simp [dimerTraceProduct]

/-- No external arithmetic is trusted. The requested key must occur in a
checked leaf and all lookups made there must succeed at lower degree. -/
theorem WickTree.sound (T : WickTree) (hD : 0 < D) (hDb : D ≤ b)
    (ht : T.all (WickTree.check D b T) = true) (key : List ℕ) (q : ℚ)
    (he : T.lookup key = some q) : q = dimerWishartTraceTable D b key := by
  have hc := WickTree.of_find _ T ht key (WickTree.index key) q he
  match key with
  | [] =>
    rw [wickTable_nil hD hDb]
    exact beq_iff_eq.mp hc
  | 0 :: _ | 1 :: _ => simp [WickTree.check] at hc
  | (k + 2) :: rs =>
    rw [WickTree.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    have hp : ∀ r ∈ rs, 0 < r := fun r hr ↦ of_decide_eq_true (hc.1 r hr)
    apply mul_left_cancel₀ (show ((b * D + (k + 1 + rs.sum) : ℕ) : ℚ) ≠ 0 by positivity)
    rw [dimerWishartTraceTable_step hD hDb _ _ hp]
    refine T.weighted_eq _ _ hc.2 _ ?_
    intro p hm v hv
    obtain ⟨hs, hpos⟩ := wickChildren_valid D b k rs hp p hm
    have hsmall : (wickKey p.2).sum < ((k + 2) :: rs).sum := by
      have := wickKey_sum_le p.2
      rw [List.sum_cons]
      omega
    exact (WickTree.sound T hD hDb ht _ _ hv).trans (wickKey_table hD hDb _ hpos)
termination_by key.sum

/-- Read the descending Bell key from a tree indexed in ascending order.
Fallback keeps the equality valid even outside the supplied finite table. -/
def WickTree.trace (T : WickTree) (D b : ℕ) (rs : List ℕ) : ℚ :=
  if rs.all (fun r ↦ decide (0 < r)) then
    (T.lookup rs.reverse).getD (dimerWishartTraceTable D b rs)
  else dimerWishartTraceTable D b rs

theorem WickTree.trace_eq (T : WickTree) (hD : 0 < D) (hDb : D ≤ b)
    (ht : T.all (WickTree.check D b T) = true) (rs : List ℕ) :
    T.trace D b rs = dimerWishartTraceTable D b rs := by
  unfold WickTree.trace
  split
  · rename_i h
    cases hv : T.lookup rs.reverse with
    | none => rfl
    | some q =>
      have hp : ∀ r ∈ rs, 0 < r := fun r hr ↦ of_decide_eq_true ((List.all_eq_true.mp h) r hr)
      exact (T.sound hD hDb ht _ _ hv).trans (wickTable_perm hD hDb rs hp (List.reverse_perm rs))
  · rfl

end PEPSProofs.ReadoutBorn
