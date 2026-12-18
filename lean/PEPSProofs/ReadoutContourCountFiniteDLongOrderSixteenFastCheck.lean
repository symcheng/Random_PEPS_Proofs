import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenTable

/-! A compact transition check compares packed suffixes directly.
Decoded words are needed only to check witnessed returns. -/

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate

open LongRateCertificate

noncomputable section

private def bits (record offset width : ℕ) : ℕ :=
  (record >>> offset) % 2 ^ width

private def sourceCode (s : Fin rawStates) : ℕ := bits (rawField s.val) 0 32

private def destination (s : Fin rawStates) (r : Fin 3) : ℕ :=
  bits (rawField s.val) (48 + 23 * r.val) 19

private def witnessLength (s : Fin rawStates) (r : Fin 3) : ℕ :=
  2 * bits (rawField s.val) (67 + 23 * r.val) 4

private theorem digits_length (length code : ℕ) : (decodeLatest length code).length = length := by
  induction length generalizing code with
  | zero => rfl
  | succ n ih => simp [decodeLatest, ih]

private theorem word_length (length code : ℕ) : (decodeWord length code).length = length := by
  simp [decodeWord, digits_length]

private theorem word_append (length code : ℕ) (r : Fin 3) :
    decodeWord (length + 1) (4 * code + r.val) = decodeWord length code ++ [r] := by
  have h₃ : r.val < 3 := r.isLt
  have h₄ : r.val < 4 := by omega
  have hMod : (4 * code + r.val) % 4 % 3 = r.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h₄, Nat.mod_eq_of_lt h₃]
  have hDiv : (4 * code + r.val) / 4 = code := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h₄, Nat.zero_add]
  have hr : (⟨(4 * code + r.val) % 4 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = r := Fin.ext hMod
  simp only [decodeWord, decodeLatest, List.reverse_cons, hr, hDiv]

private theorem word_suffix_of_mod {length total code longer : ℕ}
    (hLength : length ≤ total) (hCode : code % 4 ^ length = longer % 4 ^ length) :
    (decodeWord length code).IsSuffix (decodeWord total longer) := by
  apply List.IsPrefix.reverse
  induction length generalizing total code longer with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨l, rfl⟩ : ∃ l, total = l + 1 := ⟨total - 1, by omega⟩
    have hProduct : code % (4 * 4 ^ k) = longer % (4 * 4 ^ k) := by
      simpa only [pow_succ'] using hCode
    have hHead : code % 4 = longer % 4 := by
      have he := congrArg (· % 4) hProduct
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at he
      exact he
    have hTail : code / 4 % 4 ^ k = longer / 4 % 4 ^ k := by
      have he := congrArg (· / 4) hProduct
      simpa only [Nat.mod_mul_right_div_self] using he
    simp only [decodeLatest, hHead]
    obtain ⟨rest, hr⟩ := ih (total := l) (by omega) hTail
    exact ⟨rest, by rw [List.cons_append, hr]⟩

private def compactTransition (s : Fin rawStates) (r : Fin 3) : Bool :=
  let code := sourceCode s
  let length := code.log2 / 2 + 1
  let longer := 4 * code + r.val
  let d := destination s r
  if hd : d < rawStates then
    let next := sourceCode ⟨d, hd⟩
    let nextLength := next.log2 / 2
    decide (nextLength ≤ length) && decide (next % 4 ^ nextLength = longer % 4 ^ nextLength)
  else
    let w := witnessLength s r
    decide (0 < w) && decide (w ≤ length) &&
      decide (completionDisplacement 0 (decodeWord w longer) = 0)

private theorem transition_of_compact (s : Fin rawStates) (r : Fin 3)
    (h : compactTransition s r = true) : baseData.checkTransition s r = true := by
  let code := sourceCode s
  let length := code.log2 / 2 + 1
  let longer := 4 * code + r.val
  let d := destination s r
  have hMem : (baseData.memory s ++ [r]) = decodeWord length longer :=
    (word_append (code.log2 / 2) code r).symm
  have hNext : baseData.next s r = if hd : d < rawStates then some ⟨d, hd⟩ else none := rfl
  unfold ContourMemoryData.checkTransition
  rw [hNext]
  by_cases hd : d < rawStates
  · rw [dite_eq_left hd]
    have hd' : destination s r < rawStates := hd
    have hc : (sourceCode ⟨d, hd⟩).log2 / 2 ≤ length ∧
        sourceCode ⟨d, hd⟩ % 4 ^ ((sourceCode ⟨d, hd⟩).log2 / 2) =
          longer % 4 ^ ((sourceCode ⟨d, hd⟩).log2 / 2) := by
      simpa only [compactTransition, dite_eq_left hd', Bool.and_eq_true, decide_eq_true_eq] using h
    rw [List.isSuffixOf_iff_suffix, hMem]
    exact word_suffix_of_mod hc.1 hc.2
  · rw [dite_eq_right hd]
    let w := witnessLength s r
    have hd' : ¬ destination s r < rawStates := hd
    have hc : (0 < w ∧ w ≤ length) ∧ completionDisplacement 0 (decodeWord w longer) = 0 := by
      simpa only [compactTransition, dite_eq_right hd', Bool.and_eq_true, decide_eq_true_eq] using h
    have hWitness : baseData.returnWord s r = decodeWord w longer := rfl
    have hSuffix : (decodeWord w longer).IsSuffix (decodeWord length longer) := word_suffix_of_mod hc.1.2 rfl
    simp only [hWitness, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, hc.2⟩, by rw [hMem]; exact hSuffix.isInfix⟩
    intro he
    have hl := word_length w longer
    rw [he, List.length_nil] at hl
    exact (Nat.ne_of_gt hc.1.1) hl.symm

private def label (s : Option (Fin countStates)) : ℕ :=
  s.elim 0 fun t ↦ t.val + 1

private def unlabel (a : ℕ) : Option (Fin countStates) :=
  if a = 0 then none else some (countStateAt (a - 1))

private theorem unlabel_label (s : Option (Fin countStates)) : unlabel (label s) = s := by
  cases s with
  | none => rfl
  | some t =>
    have h : countStateAt t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    simp [unlabel, label, h]

private def sortPair (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private theorem sortPair_perm (a b : ℕ) : [a, b].Perm [(sortPair a b).1, (sortPair a b).2] := by
  unfold sortPair
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ []

private def sortThree (a b c : ℕ) : List ℕ :=
  let p := sortPair a b
  let q := sortPair p.2 c
  let r := sortPair p.1 q.1
  [r.1, r.2, q.2]

private theorem sortThree_perm (a b c : ℕ) : [a, b, c].Perm (sortThree a b c) := by
  let p := sortPair a b
  let q := sortPair p.2 c
  have h₁ : [a, b, c].Perm [p.1, p.2, c] := (sortPair_perm a b).append_right [c]
  have h₂ : [p.1, p.2, c].Perm [p.1, q.1, q.2] := (sortPair_perm p.2 c).cons p.1
  exact h₁.trans (h₂.trans ((sortPair_perm p.1 q.1).append_right [q.2]))

private def sortThreeList : List ℕ → List ℕ
  | [a, b, c] => sortThree a b c
  | xs => xs

private theorem sortThreeList_perm : ∀ xs : List ℕ, xs.Perm (sortThreeList xs)
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | [_, _] => List.Perm.refl _
  | [a, b, c] => sortThree_perm a b c
  | _ :: _ :: _ :: _ :: _ => List.Perm.refl _

private def countRowWords (s : Fin rawStates) : List ℕ :=
  sortThreeList ((projectedSuccessors baseData.next project s).map label)

private def quotientRowWords (s : Fin rawStates) : List ℕ :=
  sortThreeList ((projectedSuccessors countNext id (project s)).map label)

private theorem permutation_of_sorted_eq (s : Fin rawStates)
    (h : countRowWords s = quotientRowWords s) :
    (projectedSuccessors baseData.next project s).Perm (projectedSuccessors countNext id (project s)) := by
  have hl := sortThreeList_perm ((projectedSuccessors baseData.next project s).map label)
  have hr := sortThreeList_perm ((projectedSuccessors countNext id (project s)).map label)
  change List.Perm _ (countRowWords s) at hl
  change List.Perm _ (quotientRowWords s) at hr
  rw [← h] at hr
  have hp := (hl.trans hr.symm).map unlabel
  simpa only [List.map_map, show unlabel ∘ label = id from funext unlabel_label, List.map_id] using hp

/-- Fast arithmetic and witnessed return checks for an original suffix row. -/
def compactRawRowCheck (i : ℕ) : Bool :=
  let s := stateAt i
  ((List.finRange 3).all (compactTransition s)) && decide (countRowWords s = quotientRowWords s)

theorem rawRowCheck_of_compact (i : ℕ) (h : compactRawRowCheck i = true) :
    rawRowCheck i = true := by
  have hc : ((List.finRange 3).all (compactTransition (stateAt i))) = true ∧
      countRowWords (stateAt i) = quotientRowWords (stateAt i) := by
    simpa only [compactRawRowCheck, Bool.and_eq_true, decide_eq_true_eq] using h
  simp only [rawRowCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨List.all_eq_true.mpr fun r hr ↦ transition_of_compact _ _ (List.all_eq_true.mp hc.1 r hr),
    permutation_of_sorted_eq _ hc.2⟩

theorem rawSpan_of_compact (h : checkedSpan compactRawRowCheck 0 rawStates = true) :
    checkedSpan rawRowCheck 0 rawStates = true := by
  exact List.all_eq_true.mpr fun i hi ↦ rawRowCheck_of_compact i (List.all_eq_true.mp h i hi)

end

end PEPSProofs.ReadoutBorn.OrderSixteenRate
