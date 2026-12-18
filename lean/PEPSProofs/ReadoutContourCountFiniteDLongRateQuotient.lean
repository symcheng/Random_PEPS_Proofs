import PEPSProofs.ReadoutContourCountFiniteDLongSeeded

/-! Quotient the finite seed computation by successor multisets. The
original suffix automaton continues to justify the accepted words.
Only its arithmetic counts are computed on the smaller quotient. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- The successor multiset projected to the states used for counting. -/
def projectedSuccessors {State CountState : Type*} (next : State → Fin 3 → Option State)
    (project : State → CountState) (s : State) : List (Option CountState) :=
  (List.finRange 3).map fun a ↦ (next s a).map project

/-- A permutation of successor lists preserves every weighted row sum. -/
theorem projectedSuccessorSum_eq {State CountState : Type*}
    (next : State → Fin 3 → Option State) (countNext : CountState → Fin 3 → Option CountState)
    (project : State → CountState) (s : State)
    (h : (projectedSuccessors next project s).Perm
      (projectedSuccessors countNext id (project s))) (weight : CountState → ℕ) :
    (∑ a : Fin 3, (next s a).elim 0 (fun t ↦ weight (project t))) =
      ∑ a : Fin 3, (countNext (project s) a).elim 0 weight := by
  have hSum := (h.map (fun q : Option CountState ↦ q.elim 0 weight)).sum_eq
  simp only [projectedSuccessors, List.map_map] at hSum
  have hl (a : Fin 3) :
      ((fun q : Option CountState ↦ q.elim 0 weight) ∘ fun a ↦ (next s a).map project) a =
        (next s a).elim 0 (fun t ↦ weight (project t)) := by
    cases e : next s a <;> simp [e]
  have hr (a : Fin 3) :
      ((fun q : Option CountState ↦ q.elim 0 weight) ∘ fun a ↦ (countNext (project s) a).map id) a =
        (countNext (project s) a).elim 0 weight := by
    cases e : countNext (project s) a <;> simp [e]
  simp only [funext hl, funext hr, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at hSum
  exact hSum

/-- The quotient need not preserve letters individually. Matching
the three projected successors with multiplicity preserves each count. -/
theorem contourAcceptCount_eq_of_successorPerm {State CountState : Type*}
    (next : State → Fin 3 → Option State) (countNext : CountState → Fin 3 → Option CountState)
    (project : State → CountState)
    (h : ∀ s, (projectedSuccessors next project s).Perm
      (projectedSuccessors countNext id (project s))) (k : ℕ) (s : State) :
    contourAcceptCount next k s = contourAcceptCount countNext k (project s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [contourAcceptCount]
    calc
      _ = ∑ a : Fin 3, (next s a).elim 0 (fun t ↦ contourAcceptCount countNext k (project t)) := by
        apply Finset.sum_congr rfl
        intro a _
        cases next s a with
        | none => rfl
        | some t => exact ih t
      _ = _ := projectedSuccessorSum_eq next countNext project s (h s) _

theorem checkContourCountPrefix_of_count_eq {n last : ℕ}
    (next : Fin n → Fin 3 → Option (Fin n)) (rows : ℕ → Fin n → ℕ)
    (h : ∀ k ≤ last, ∀ s, contourAcceptCount next k s = rows k s) :
    checkContourCountPrefix next last rows = true := by
  unfold checkContourCountPrefix
  refine List.all_eq_true.mpr fun k hk ↦ List.all_eq_true.mpr fun s _ ↦ ?_
  have hK : k ≤ last := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  cases k with
  | zero =>
    exact decide_eq_true ((h 0 hK s).symm)
  | succ k =>
    apply decide_eq_true
    rw [← h (k + 1) hK, contourAcceptCount]
    apply Finset.sum_congr rfl
    intro a _
    cases next s a with
    | none => rfl
    | some t => exact h k (by omega) t

namespace ContourMemoryData

variable {n countStates : ℕ} (data : ContourMemoryData n)

/-- Transfer a certified seed and row inequalities on counting classes
to the actual suffix automaton. -/
theorem checkSeed_of_successorPerm
    (countNext : Fin countStates → Fin 3 → Option (Fin countStates)) (project : Fin n → Fin countStates)
    {seed : ℕ} {rows : ℕ → Fin countStates → ℕ} {weight : Fin countStates → ℕ}
    {numerator denominator : ℕ}
    (hLegal : data.check = true)
    (hPerm : ∀ s, (projectedSuccessors data.next project s).Perm
      (projectedSuccessors countNext id (project s)))
    (hSeed : checkContourCountPrefix countNext seed rows = true)
    (hDen : 0 < denominator)
    (hRows : ∀ s, rows seed s ≤ weight s ∧
      denominator * (∑ a : Fin 3, (countNext s a).elim 0 weight) ≤ numerator * weight s) :
    data.checkSeed seed (fun k s ↦ rows k (project s)) (fun s ↦ weight (project s)) numerator denominator =
      true := by
  have hSeedLift : checkContourCountPrefix data.next seed (fun k s ↦ rows k (project s)) = true :=
    checkContourCountPrefix_of_count_eq _ _ (fun k hk s ↦
      (contourAcceptCount_eq_of_successorPerm data.next countNext project hPerm k s).trans
        (contourAcceptCount_eq_of_prefix_check hSeed hk (project s)))
  unfold checkSeed
  simp only [Bool.and_eq_true, decide_eq_true_eq, hLegal, hSeedLift, hDen, true_and]
  apply List.all_eq_true.mpr
  intro s _
  rw [projectedSuccessorSum_eq data.next countNext project s (hPerm s)]
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hRows (project s)

end ContourMemoryData

end PEPSProofs.ReadoutBorn
