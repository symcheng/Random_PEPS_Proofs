import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! The binary deletion masks cover all outer flag lists for a two-white
generation, including when the other selected white site is not visible. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private def pairWord (length spectator mask : ℕ) : List ℕ :=
  (List.range length).map fun j ↦
    if spectator = j then 1
    else if mask.testBit (j - if spectator < j then 1 else 0) then 2 else 0

private theorem pairWord_at_head (n mask : ℕ) :
    pairWord (n + 1) 0 mask = 1 :: pairWord n n mask := by
  simp only [pairWord, List.range_succ_eq_map, List.map_cons, List.map_map, ite_true]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  change (if 0 = j + 1 then 1 else
    if mask.testBit ((j + 1) - if 0 < j + 1 then 1 else 0) then 2 else 0) =
    (if n = j then 1 else if mask.testBit (j - if n < j then 1 else 0) then 2 else 0)
  rw [ite_eq_right (by omega : ¬ 0 = j + 1), ite_eq_left (by omega : 0 < j + 1),
    ite_eq_right (by omega : ¬ n = j), ite_eq_right (by omega : ¬ n < j)]
  simp

private theorem pairWord_ordinary_head (n spectator mask bit : ℕ) (hb : bit ≤ 1) :
    pairWord (n + 1) (spectator + 1) (2 * mask + bit) =
      (if bit = 1 then 2 else 0) :: pairWord n spectator mask := by
  simp only [pairWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · have hBit : (2 * mask + bit).testBit 0 = decide (bit = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.pow_zero, Nat.div_one]
      have hMod : (2 * mask + bit) % 2 = bit := by omega
      rw [hMod]
    simp [hBit]
  · apply List.map_congr_left
    intro j _
    have hIndex : (j + 1) - (if spectator < j then 1 else 0) =
        (j - (if spectator < j then 1 else 0)) + 1 := by split <;> omega
    have hDiv : (2 * mask + bit) / 2 = mask := by omega
    change (if spectator + 1 = j + 1 then 1 else
      if (2 * mask + bit).testBit ((j + 1) - if spectator + 1 < j + 1 then 1 else 0) then 2 else 0) =
      (if spectator = j then 1 else if mask.testBit (j - if spectator < j then 1 else 0) then 2 else 0)
    simp only [Nat.succ_inj, Nat.succ_lt_succ_iff, hIndex, Nat.testBit_succ, hDiv]

private theorem exists_pairWord (flags : List ℕ) (hFlags : ∀ f ∈ flags, f ≤ 2)
    (hCount : flags.count 1 ≤ 1) :
    ∃ (spectator mask : ℕ), spectator ≤ flags.length ∧
      (spectator = flags.length ↔ 1 ∉ flags) ∧
      mask < (if spectator < flags.length then 2 ^ (flags.length - 1) else 2 ^ flags.length) ∧
      pairWord flags.length spectator mask = flags := by
  induction flags with
  | nil => exact ⟨0, 0, by simp [pairWord]⟩
  | cons f flags ih =>
    have hF : f ≤ 2 := hFlags f (by simp)
    have hTail : ∀ g ∈ flags, g ≤ 2 := fun g hg ↦ hFlags g (List.mem_cons_of_mem f hg)
    have hCount' : flags.count 1 ≤ 1 := by
      by_cases hf : f = 1 <;> simp_all
    obtain ⟨spectator, mask, hs, hAbsent, hMask, hEq⟩ := ih hTail hCount'
    by_cases hf : f = 1
    · subst f
      have hZero : flags.count 1 = 0 := by
        have h := List.count_cons_self (a := 1) (l := flags)
        omega
      have hMissing : 1 ∉ flags := List.count_eq_zero.mp hZero
      have hsEq := hAbsent.mpr hMissing
      subst spectator
      refine ⟨0, mask, by simp, by simp, ?_, ?_⟩
      · simpa using hMask
      · simp only [List.length_cons, pairWord_at_head, hEq]
    · let bit : ℕ := if f = 2 then 1 else 0
      have hb : bit ≤ 1 := by dsimp only [bit]; split <;> omega
      have hbEq : (if bit = 1 then 2 else 0) = f := by
        dsimp only [bit]
        by_cases hf₂ : f = 2
        · simp [hf₂]
        · have hf₀ : f = 0 := by omega
          simp [hf₀]
      refine ⟨spectator + 1, 2 * mask + bit, by simpa only [List.length_cons] using Nat.succ_le_succ hs,
        ?_, ?_, ?_⟩
      · simpa [Ne.symm hf, Nat.succ_inj] using hAbsent
      · simp only [List.length_cons, Nat.succ_lt_succ_iff]
        by_cases hi : spectator < flags.length
        · simp only [hi, ite_true] at hMask ⊢
          have hLen : (flags.length + 1) - 1 = (flags.length - 1) + 1 := by omega
          rw [hLen, pow_succ]
          omega
        · simp only [hi, ite_false, pow_succ]
          rw [ite_eq_right hi] at hMask
          omega
      · simp only [List.length_cons, pairWord_ordinary_head _ _ _ _ hb, hbEq, hEq]

/-- With no selected outer site, the out-of-range spectator index leaves
the original positions unchanged. The same masks then encode the isolated row. -/
theorem whiteIsolated_has_encoded_layout (flags : List ℕ)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hCount : flags.count 1 = 0) :
    ∃ mask : ℕ, mask < 2 ^ flags.length ∧
      (List.range flags.length).map (fun j ↦ if mask.testBit j then 2 else 0) = flags := by
  obtain ⟨spectator, mask, _, hAbsent, hMask, hEq⟩ :=
    exists_pairWord flags hFlags (by omega)
  have h := hAbsent.mpr (List.count_eq_zero.mp hCount)
  subst spectator
  refine ⟨mask, by simpa using hMask, ?_⟩
  refine Eq.trans ?_ hEq
  unfold pairWord
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp [Nat.ne_of_gt hj', Nat.not_lt_of_ge hj'.le]

/-- Every list of ordinary, selected and deleted outer sites with at
most one selected site appears among the verified pair layouts. -/
theorem whitePair_has_encoded_layout (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hCount : flags.count 1 ≤ 1) :
    ∃ (spectator deleted : ℕ), spectator ≤ (generationOuterPositions c).length ∧
      deleted < whitePairDeletionCount c spectator ∧
      generationWhitePairPrice c spectator deleted = generationLocalPrice c 1 flags := by
  obtain ⟨spectator, deleted, hs, _, hd, he⟩ := exists_pairWord flags hFlags hCount
  refine ⟨spectator, deleted, hs.trans hLen.le, by simpa only [whitePairDeletionCount, ← hLen] using hd, ?_⟩
  change generationLocalPrice c 1 (pairWord (generationOuterPositions c).length spectator deleted) =
    generationLocalPrice c 1 flags
  rw [← hLen, he]

end PEPSProofs.CheckerboardWhiteGeneration
