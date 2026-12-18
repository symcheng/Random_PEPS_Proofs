import PEPSProofs.ReadoutContourCountFiniteDLongSimpleClosure
import PEPSProofs.ReadoutContourCountFiniteDLongSeeded

/-! Count closing blocks by fixed-width digits. In diagonal grid
coordinates each relative step advances either zero or one in each
coordinate, so endpoint transport is an integer shift. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private theorem simpleTurnBlock_noReturn {h : Fin 4} {walk word : List (Fin 3)}
    (hs : simpleTurnBlock h walk) (hw : word ≠ [])
    (hz : completionDisplacement 0 word = 0) : ¬ word.IsInfix walk := by
  rintro ⟨pre, post, he⟩
  let initial : Fin 4 × (ℤ × ℤ) := (h, 0)
  let before := pre.foldl advanceTurn initial
  let after := word.foldl advanceTurn before
  change ((walk.scanl advanceTurn initial).map Prod.snd).Nodup at hs
  rw [← he, List.scanl_append, List.map_append] at hs
  have hs' := (List.nodup_append.mp hs).1
  rw [List.scanl_append, List.map_append] at hs'
  have hDisjoint := (List.nodup_append.mp hs').2.2
  have hLeft : before.2 ∈ (pre.scanl advanceTurn initial).map Prod.snd :=
    List.mem_map.mpr ⟨before, List.mem_of_getLast? List.getLast?_scanl, rfl⟩
  have hRight : before.2 ∈ ((word.scanl advanceTurn before).tail).map Prod.snd := by
    have hLast : ((word.scanl advanceTurn before).tail).getLast? = some after := by
      rw [List.getLast?_tail, List.length_scanl, ite_eq_right (by simpa using hw), List.getLast?_scanl]
    exact List.mem_map.mpr ⟨after, List.mem_of_getLast? hLast,
      advanceTurn_returns_of_zero_displacement word hz before.1 before.2⟩
  exact hDisjoint _ hLeft _ hRight rfl

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

private theorem accepts_word_without_return (pre word : List (Fin 3)) (s : State)
    (hm : (A.memory s).IsSuffix pre)
    (hc : ∀ u : List (Fin 3), u ≠ [] → completionDisplacement 0 u = 0 → ¬ u.IsInfix (pre ++ word)) :
    word ∈ A.accepted s word.length := by
  induction word generalizing pre s with
  | nil => simp [accepted]
  | cons a word ih =>
    have hSuffix : (A.memory s ++ [a]).IsSuffix (pre ++ [a]) := by
      obtain ⟨lead, he⟩ := hm
      exact ⟨lead, by rw [← List.append_assoc, he]⟩
    cases hn : A.next s a with
    | none =>
      obtain ⟨u, hu, hz, hr⟩ := A.reject_return hn
      exact (hc u hu hz (by
        have h := hr.trans (hSuffix.isInfix.trans (List.prefix_append (pre ++ [a]) word).isInfix)
        simpa only [List.append_assoc, List.singleton_append] using h)).elim
    | some t =>
      rw [List.length_cons, accepted]
      apply Finset.mem_biUnion.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      rw [hn, Option.elim_some]
      apply Finset.mem_image.mpr
      refine ⟨word, ih (pre ++ [a]) t ((A.keep_suffix hn).trans hSuffix) ?_, rfl⟩
      simpa only [List.append_assoc, List.singleton_append] using hc

/-- A simple closing block passes every witnessed local return check. -/
theorem accepts_simpleTurnBlock {h : Fin 4} {word : List (Fin 3)} (hs : simpleTurnBlock h word) :
    word ∈ A.accepted A.start word.length :=
  A.accepts_word_without_return [] word A.start (by rw [A.start_empty]) (fun _ hn hz ↦ by
    simpa only [List.nil_append] using simpleTurnBlock_noReturn hs hn hz)

end ContourMemoryAutomaton

/-- Increment in the linearized diagonal grid. -/
def packedStepIndex (stride : ℕ) (heading : Fin 4) : ℕ :=
  if heading = 0 then stride + 1 else if heading = 1 then 1
  else if heading = 2 then 0 else stride

/-- An index obtained by adding the diagonal increments. -/
def packedTurnIndex (stride : ℕ) : Fin 4 → List (Fin 3) → ℕ
  | _, [] => 0
  | h, r :: ts => packedStepIndex stride (turn h r) + packedTurnIndex stride (turn h r) ts

private theorem packedStepIndex_le (stride : ℕ) (heading : Fin 4) :
    packedStepIndex stride heading ≤ stride + 1 := by
  fin_cases heading <;> simp [packedStepIndex]

theorem packedTurnIndex_le (stride : ℕ) (heading : Fin 4) (word : List (Fin 3)) :
    packedTurnIndex stride heading word ≤ word.length * (stride + 1) := by
  induction word generalizing heading with
  | nil => simp [packedTurnIndex]
  | cons r ts ih =>
    simp only [packedTurnIndex, List.length_cons, Nat.add_mul, one_mul]
    exact (Nat.add_le_add (packedStepIndex_le _ _) (ih _)).trans_eq (Nat.add_comm _ _)

private theorem packedStepIndex_eq (stride : ℕ) (h : Fin 4) :
    (2 : ℤ) * (packedStepIndex stride h : ℤ) =
      ((step h).1 + (step h).2 + 1) + (stride : ℤ) * ((step h).1 - (step h).2 + 1) := by
  fin_cases h <;> simp [packedStepIndex, step] <;> ring

private theorem completionDisplacement_cons (h : Fin 4) (r : Fin 3) (word : List (Fin 3)) :
    completionDisplacement h (r :: word) = step (turn h r) + completionDisplacement (turn h r) word := by
  unfold completionDisplacement
  simp only [List.foldl_cons, advanceTurn, zero_add]
  nth_rw 1 [← add_zero (step (turn h r))]
  rw [advanceTurn_translate]

/-- At fixed length, exact equal displacements yield equal packed indices. -/
theorem packedTurnIndex_eq (stride : ℕ) (h : Fin 4) (word : List (Fin 3)) :
    (2 : ℤ) * (packedTurnIndex stride h word : ℤ) =
      ((completionDisplacement h word).1 + (completionDisplacement h word).2 + word.length) +
      (stride : ℤ) *
        ((completionDisplacement h word).1 - (completionDisplacement h word).2 + word.length) := by
  induction word generalizing h with
  | nil => simp [packedTurnIndex, completionDisplacement]
  | cons r ts ih =>
    simp only [packedTurnIndex, List.length_cons, Nat.cast_add, Nat.cast_one,
      completionDisplacement_cons, Prod.fst_add, Prod.snd_add]
    linarith only [packedStepIndex_eq stride (turn h r), ih (turn h r)]

/-- The executable packed recurrence uses one natural number per state
and entering heading. Only the base case tests the terminal heading. -/
def packedTerminalCount {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State) (width stride : ℕ) :
    ℕ → State → Fin 4 → ℕ
  | 0, _, h => if good h then 1 else 0
  | k + 1, s, h => ∑ r : Fin 3,
    let d := turn h r
    (next s r).elim 0 fun t ↦ packedTerminalCount good next width stride k t d <<< (width * packedStepIndex stride d)

/-- Contribution of one turn to the next layer of the packed count. -/
def packedTerminalColumn {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3) : ℕ :=
  let d := turn h r
  (next s r).elim 0 fun t ↦ packedTerminalCount good next width stride k t d <<< (width * packedStepIndex stride d)

theorem packedTerminalColumn_none {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3)
    (hn : next s r = none) : packedTerminalColumn good next width stride k s h r = 0 := by
  simp [packedTerminalColumn, hn]

theorem packedTerminalColumn_some {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3) (t : State) (d : Fin 4) (value : ℕ)
    (hn : next s r = some t) (hd : turn h r = d)
    (hv : packedTerminalCount good next width stride k t d = value) :
    packedTerminalColumn good next width stride k s h r = value <<< (width * packedStepIndex stride d) := by
  simp only [packedTerminalColumn, hn, Option.elim_some, hd, hv]

theorem packedTerminalCount_succ_certificate {State : Type*} (good : Fin 4 → Bool)
    (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (a b c : ℕ)
    (hA : packedTerminalColumn good next width stride k s h 0 = a)
    (hB : packedTerminalColumn good next width stride k s h 1 = b)
    (hC : packedTerminalColumn good next width stride k s h 2 = c) :
    packedTerminalCount good next width stride (k + 1) s h = a + b + c := by
  rw [packedTerminalCount, Fin.sum_univ_three]
  change packedTerminalColumn good next width stride k s h 0 + packedTerminalColumn good next width stride k s h 1 +
    packedTerminalColumn good next width stride k s h 2 = _
  rw [hA, hB, hC]

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

theorem packedTerminalCount_eq_sum (good : Fin 4 → Bool) (width stride k : ℕ) (s : State) (h : Fin 4) :
    packedTerminalCount good A.next width stride k s h =
      ∑ word ∈ A.accepted s k,
        if good (word.foldl turn h) then (2 ^ width) ^ packedTurnIndex stride h word else 0 := by
  induction k generalizing s h with
  | zero => simp [packedTerminalCount, accepted, packedTurnIndex]
  | succ k ih =>
    rw [packedTerminalCount, accepted, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro r _
      cases hn : A.next s r with
      | none => simp
      | some t =>
        simp only [ Option.elim_some, Finset.sum_image List.cons_injective.injOn,
          List.foldl_cons, packedTurnIndex, Nat.shiftLeft_eq, ← pow_mul, ih]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro word _
        rw [ite_mul, zero_mul, Nat.mul_add, pow_add, mul_comm]
        rfl
    · intro r _ q _ hrq
      apply Finset.disjoint_left.mpr
      intro word hr hq
      cases hr' : A.next s r with
      | none => simp [hr'] at hr
      | some v =>
        cases hq' : A.next s q with
        | none => simp [hq'] at hq
        | some u =>
          simp only [hr', hq', Option.elim_some, Finset.mem_image] at hr hq
          obtain ⟨tail, _, rfl⟩ := hr
          obtain ⟨pre, _, he⟩ := hq
          exact hrq (List.cons.inj he).1.symm

end ContourMemoryAutomaton

/-- The executable packed recurrence uses one natural number per state
and entering heading. -/
def packedEndpointCount {State : Type*} (next : State → Fin 3 → Option State) (width stride : ℕ) :
    ℕ → State → Fin 4 → ℕ :=
  packedTerminalCount (fun _ ↦ true) next width stride

/-- Contribution of one turn to the next layer of the packed count. -/
def packedEndpointColumn {State : Type*} (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3) : ℕ :=
  packedTerminalColumn (fun _ ↦ true) next width stride k s h r

theorem packedEndpointColumn_none {State : Type*} (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3)
    (hn : next s r = none) : packedEndpointColumn next width stride k s h r = 0 :=
  packedTerminalColumn_none (fun _ ↦ true) next width stride k s h r hn

theorem packedEndpointColumn_some {State : Type*} (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (r : Fin 3) (t : State) (d : Fin 4) (value : ℕ)
    (hn : next s r = some t) (hd : turn h r = d)
    (hv : packedEndpointCount next width stride k t d = value) :
    packedEndpointColumn next width stride k s h r = value <<< (width * packedStepIndex stride d) :=
  packedTerminalColumn_some (fun _ ↦ true) next width stride k s h r t d value hn hd hv

theorem packedEndpointCount_succ_certificate {State : Type*} (next : State → Fin 3 → Option State)
    (width stride k : ℕ) (s : State) (h : Fin 4) (a b c : ℕ)
    (hA : packedEndpointColumn next width stride k s h 0 = a)
    (hB : packedEndpointColumn next width stride k s h 1 = b)
    (hC : packedEndpointColumn next width stride k s h 2 = c) :
    packedEndpointCount next width stride (k + 1) s h = a + b + c :=
  packedTerminalCount_succ_certificate (fun _ ↦ true) next width stride k s h a b c hA hB hC

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

theorem packedEndpointCount_eq_sum (width stride k : ℕ) (s : State) (h : Fin 4) :
    packedEndpointCount A.next width stride k s h =
      ∑ word ∈ A.accepted s k, (2 ^ width) ^ packedTurnIndex stride h word := by
  simpa only [packedEndpointCount, ↓reduceIte] using
    A.packedTerminalCount_eq_sum (fun _ ↦ true) width stride k s h

end ContourMemoryAutomaton

/-- A digit cannot borrow from other exponents when the whole
distribution contains strictly fewer words than the radix. -/
theorem packedDistribution_digit {α : Type*} (s : Finset α) (index : α → ℕ)
    {base : ℕ} (hBase : 1 < base) (hCard : s.card < base) (j : ℕ) :
    ((∑ a ∈ s, base ^ index a) / base ^ j) % base = (s.filter fun a ↦ index a = j).card := by
  let low := ∑ a ∈ s.filter (fun a ↦ index a < j), base ^ index a
  let hits := (s.filter (fun a ↦ index a = j)).card
  let high := ∑ a ∈ s.filter (fun a ↦ j < index a), base ^ index a
  have hLow : low < base ^ j := by
    cases j with
    | zero => simp [low]
    | succ j =>
      have hh := Finset.card_filter_le s (fun a ↦ index a < j + 1)
      calc
        _ ≤ ∑ _a ∈ s.filter (fun a ↦ index a < j + 1), base ^ j := by
          apply Finset.sum_le_sum
          intro a ha
          exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)
        _ = (s.filter (fun a ↦ index a < j + 1)).card * base ^ j := by simp
        _ < base * base ^ j := Nat.mul_lt_mul_of_pos_right (hh.trans_lt hCard) (by positivity)
        _ = _ := by rw [pow_succ']
  have hHigh : base ^ (j + 1) ∣ high := by
    apply Finset.dvd_sum
    intro a ha
    exact pow_dvd_pow _ (Nat.succ_le_of_lt (Finset.mem_filter.mp ha).2)
  obtain ⟨q, hq⟩ := hHigh
  have hSplit : (∑ a ∈ s, base ^ index a) = low + hits * base ^ j + high := by
    have hPart := Finset.sum_filter_add_sum_filter_not s (fun a ↦ index a < j) (fun a ↦ base ^ index a)
    have hSplit' := Finset.sum_filter_add_sum_filter_not (s.filter fun a ↦ ¬ index a < j)
      (fun a ↦ index a = j) (fun a ↦ base ^ index a)
    have hEq : ((s.filter fun a ↦ ¬ index a < j).filter fun a ↦ index a = j) =
        s.filter (fun a ↦ index a = j) := by
      have he (a : α) : (¬ index a < j) ∧ index a = j ↔ index a = j := by omega
      ext a
      simp only [Finset.mem_filter, and_assoc, he]
    have hGt : ((s.filter fun a ↦ ¬ index a < j).filter fun a ↦ ¬ index a = j) =
        s.filter (fun a ↦ j < index a) := by
      have he (a : α) : (¬ index a < j) ∧ (¬ index a = j) ↔ j < index a := by omega
      ext a
      simp only [Finset.mem_filter, and_assoc, he]
    rw [hEq, hGt] at hSplit'
    have hMatches : (∑ a ∈ s.filter (fun a ↦ index a = j), base ^ index a) = hits * base ^ j := by
      calc
        _ = ∑ _a ∈ s.filter (fun a ↦ index a = j), base ^ j := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
        _ = _ := by simp [hits]
    rw [← hPart, ← hSplit', hMatches]
    exact (Nat.add_assoc _ _ _).symm
  have hHits : hits < base := (Finset.card_filter_le _ _).trans_lt hCard
  have hp : 0 < base ^ j := by positivity
  rw [hSplit, hq, pow_succ]
  rw [show low + hits * base ^ j + base ^ j * base * q =
      low + base ^ j * (base * q + hits) by ring, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hLow, Nat.zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hHits]

namespace ContourMemoryAutomaton

variable {State : Type*} (A : ContourMemoryAutomaton State)

theorem accepted_card_le_three_pow (k : ℕ) (s : State) :
    (A.accepted s k).card ≤ 3 ^ k := by
  have h := A.accepted_card_le (fun _ ↦ 1) (by norm_num : (0 : ℝ) ≤ 3)
    (fun _ ↦ le_rfl) (fun s ↦ ?_) k s
  · exact_mod_cast (by simpa only [one_mul] using h :
      ((A.accepted s k).card : ℝ) ≤ (3 : ℝ) ^ k)
  · calc
      _ ≤ ∑ _a : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
        cases A.next s a <;> simp
      _ = _ := by simp

/-- Checked digits of the integer endpoint recurrence bound the
actual simple closing blocks at every exact target. -/
theorem simpleTurnCompletions_card_le_of_packed {width stride k cap : ℕ}
    (hWidth : 1 < 2 ^ width) (hFits : 3 ^ k < 2 ^ width)
    (heading : Fin 4) (target : ℤ × ℤ)
    (hCap : ∀ j ≤ k * (stride + 1),
      (packedEndpointCount A.next width stride k A.start heading >>> (width * j)) % 2 ^ width ≤ cap) :
    (simpleTurnCompletions k heading target).card ≤ cap := by
  classical
  let completions := simpleTurnCompletions k heading target
  by_cases hn : completions.Nonempty
  · obtain ⟨first, hf⟩ := hn
    let j := packedTurnIndex stride heading (List.ofFn first)
    have hJ : j ≤ k * (stride + 1) := by
      simpa only [j, List.length_ofFn] using packedTurnIndex_le stride heading (List.ofFn first)
    let codes := (A.accepted A.start k).filter (fun w ↦ packedTurnIndex stride heading w = j)
    have hMap : Set.MapsTo List.ofFn (↑completions : Set (Fin k → Fin 3)) (↑codes : Set (List (Fin 3))) := by
      intro w hw
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hw).2
      have ht₀ := (Finset.mem_filter.mp hf).2.2
      apply Finset.mem_filter.mpr
      constructor
      · simpa only [List.length_ofFn] using A.accepts_simpleTurnBlock hs
      · have he := packedTurnIndex_eq stride heading (List.ofFn w)
        have he₀ := packedTurnIndex_eq stride heading (List.ofFn first)
        rw [ht, List.length_ofFn] at he
        rw [ht₀, List.length_ofFn] at he₀
        dsimp only [j]
        exact_mod_cast (show (packedTurnIndex stride heading (List.ofFn w) : ℤ) =
          packedTurnIndex stride heading (List.ofFn first) by omega)
    have hDigit := packedDistribution_digit (A.accepted A.start k)
      (packedTurnIndex stride heading) hWidth ((A.accepted_card_le_three_pow k A.start).trans_lt hFits) j
    have h := hCap j hJ
    rw [Nat.shiftRight_eq_div_pow, pow_mul, A.packedEndpointCount_eq_sum, hDigit] at h
    exact (Finset.card_le_card_of_injOn _ hMap List.ofFn_injective.injOn).trans h
  · change completions.card ≤ cap
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

end ContourMemoryAutomaton

end PEPSProofs.ReadoutBorn
