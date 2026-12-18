import PEPSProofs.ReadoutContourCountFiniteDLongPatterns

/-! Finite-memory certificates for the long contour tail. A transition
may forget old directions, and may reject only a witnessed return. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

structure ContourMemoryAutomaton (State : Type*) where
  start : State
  memory : State → List (Fin 3)
  next : State → Fin 3 → Option State
  start_empty : memory start = []
  keep_suffix : ∀ {s a t}, next s a = some t → (memory t).IsSuffix (memory s ++ [a])
  reject_return : ∀ {s a}, next s a = none → ∃ u : List (Fin 3),
    u ≠ [] ∧ completionDisplacement 0 u = 0 ∧ u.IsInfix (memory s ++ [a])

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

def accepted (s : State) : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun a : Fin 3 ↦
      (A.next s a).elim ∅ fun t ↦ (accepted t n).image (List.cons a)

private theorem suffix_snoc {xs ys : List (Fin 3)} (h : xs.IsSuffix ys) (a : Fin 3) :
    (xs ++ [a]).IsSuffix (ys ++ [a]) := by
  obtain ⟨lead, he⟩ := h
  exact ⟨lead, by rw [← List.append_assoc, he]⟩

/-- Any contour word is accepted, since a kept state remembers a suffix
of the real walk and every rejection would cause a repeated vertex. -/
private theorem accept_of_no_return (word pre : List (Fin 3)) (s : State) (hm : (A.memory s).IsSuffix pre)
    (hClean : ∀ u : List (Fin 3), u ≠ [] → completionDisplacement 0 u = 0 → ¬ u.IsInfix (pre ++ word)) :
    word ∈ A.accepted s word.length := by
  induction word generalizing pre s with
  | nil => simp [accepted]
  | cons a word ih =>
    have hSuffix := suffix_snoc hm a
    cases hn : A.next s a with
    | none =>
      obtain ⟨u, hu, hZero, hRet⟩ := A.reject_return hn
      have hBad : u.IsInfix (pre ++ a :: word) := by
        have hPre := (List.prefix_append (pre ++ [a]) word).isInfix
        simpa [List.append_assoc] using hRet.trans (hSuffix.isInfix.trans hPre)
      exact (hClean u hu hZero hBad).elim
    | some t =>
      rw [List.length_cons, accepted]
      apply Finset.mem_biUnion.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      rw [hn, Option.elim_some]
      apply Finset.mem_image.mpr
      refine ⟨word, ih (pre ++ [a]) t ((A.keep_suffix hn).trans hSuffix) ?_, rfl⟩
      simpa [List.append_assoc] using hClean

theorem accepts_polygon {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w) :
    List.ofFn w ∈ A.accepted A.start k := by
  simpa only [List.length_ofFn] using A.accept_of_no_return (List.ofFn w) [] A.start
    (by rw [A.start_empty]) (fun _ hu hZero ↦ by
      simpa only [List.nil_append] using polygon_word_excludes_return_factor hw hu hZero)

/-- Every simple lattice traversal's turn word is accepted, independently
of its initial heading and translation. -/
theorem accepts_simpleWalk {word : List (Fin 3)} {heading : Fin 4} {origin : ℤ × ℤ}
    (hN : ((word.scanl turn heading).scanl (fun p d ↦ p + step d) origin).Nodup) :
    word ∈ A.accepted A.start word.length :=
  A.accept_of_no_return word [] A.start (by rw [A.start_empty]) (fun _ hn hZero ↦ by
    simpa only [List.nil_append] using simple_walk_word_excludes_return_factor hN hn hZero)

/-- A positive row potential bounds the number of accepted words. The
condition is local to a state and its three possible successor states. -/
theorem accepted_card_le (weight : State → ℝ) {rate : ℝ} (hRate : 0 ≤ rate)
    (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s) (n : ℕ) (s : State) :
    ((A.accepted s n).card : ℝ) ≤ weight s * rate ^ n := by
  induction n generalizing s with
  | zero => simpa [accepted] using hWeight s
  | succ n ih =>
    rw [accepted]
    calc
      _ ≤ ∑ a : Fin 3, (((A.next s a).elim ∅ fun t ↦ (A.accepted t n).image (List.cons a)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ a : Fin 3, (A.next s a).elim 0 weight * rate ^ n := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        cases h : A.next s a with
        | none => simp
        | some t =>
          simpa only [Option.elim_some, Finset.card_image_of_injective _ List.cons_injective] using ih t
      _ = (∑ a : Fin 3, (A.next s a).elim 0 weight) * rate ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ (rate * weight s) * rate ^ n := mul_le_mul_of_nonneg_right (hRow s) (pow_nonneg hRate _)
      _ = _ := by rw [pow_succ]; ring

/-- This is a bound on the actual polygon coefficients, independently of
how the automaton states or row potentials were generated. -/
theorem elementaryPolygonCount_le_of_row_potential (weight : State → ℝ) {rate : ℝ} (hRate : 0 ≤ rate)
    (hWeight : ∀ s, 1 ≤ weight s)
    (hRow : ∀ s, (∑ a : Fin 3, (A.next s a).elim 0 weight) ≤ rate * weight s) (n : ℕ) :
    (elementaryPolygonCount n : ℝ) ≤ weight A.start * rate ^ (2 * n + 2) := by
  have hCard : elementaryPolygonCount n ≤ (A.accepted A.start (2 * n + 2)).card := by
    unfold elementaryPolygonCount
    exact Finset.card_le_card_of_injOn List.ofFn
      (fun w hw ↦ A.accepts_polygon (Finset.mem_filter.mp hw).2) List.ofFn_injective.injOn
  exact (by exact_mod_cast hCard : (elementaryPolygonCount n : ℝ) ≤ _).trans
    (A.accepted_card_le weight hRate hWeight hRow (2 * n + 2) A.start)

end ContourMemoryAutomaton

end PEPSProofs.ReadoutBorn
