import PEPSProofs.CheckerboardWhiteGenerationThreeTriangle

/-! Encoding a two-visible-endpoint configuration in the triangle sector. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private theorem whiteTriangle_count_false (flags : List ℕ) :
    (flags.map (· == 1)).count false = flags.length - flags.count 1 := by
  induction flags with
  | nil => decide
  | cons flag flags ih =>
    have hTotal : flags.count 1 ≤ flags.length := List.count_le_length
    by_cases h : flag = 1
    · subst flag
      simp only [List.map_cons, beq_self_eq_true, List.count_cons, show (true == false) = false by decide,
        Bool.false_eq_true, ite_false, List.length_cons, ite_true, ih]
      omega
    · have hBeq : (flag == 1) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.map_cons, hBeq, List.count_cons, beq_self_eq_true, ite_true, ite_false,
        Bool.false_eq_true, List.length_cons, ih]
      omega

/-- Encode the unselected entries of any valid outer flag word by a binary
deletion mask, retaining its selected entries. -/
theorem whiteTriangle_encode (flags : List ℕ) (hFlags : ∀ f ∈ flags, f ≤ 2) :
    ∃ mask, mask < 2 ^ ((flags.map (· == 1)).count false) ∧
      whiteTriangleFlags (flags.map (· == 1)) mask = flags := by
  induction flags with
  | nil => exact ⟨0, by decide⟩
  | cons f flags ih =>
    obtain ⟨mask, hMask, hEq⟩ := ih fun g hg ↦ hFlags g (List.mem_cons_of_mem f hg)
    have hf := hFlags f (List.mem_cons_self (a := f) (l := flags))
    by_cases h : f = 1
    · subst f
      exact ⟨mask, by simpa using hMask, by simp [whiteTriangleFlags, hEq]⟩
    · let bit : ℕ := if f = 2 then 1 else 0
      have hb : bit ≤ 1 := by dsimp [bit]; split <;> omega
      have hbEq : (if bit = 1 then 2 else 0) = f := by
        dsimp only [bit]
        by_cases hf₂ : f = 2
        · simp [hf₂]
        · have hf₀ : f = 0 := by omega
          simp [hf₀]
      have hBeq : (f == 1) = false := beq_eq_false_iff_ne.mpr h
      have hBit : (2 * mask + bit).testBit 0 = decide (bit = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [Nat.pow_zero, Nat.div_one]
        rw [show (2 * mask + bit) % 2 = bit by omega]
      have hDiv : (2 * mask + bit) / 2 = mask := by omega
      refine ⟨2 * mask + bit, ?_, ?_⟩
      · simp only [List.map_cons, hBeq, List.count_cons_self, pow_succ]
        omega
      · simp only [List.map_cons, hBeq, whiteTriangleFlags, hBit, decide_eq_true_eq,
          hDiv, hEq, hbEq]

/-- Every admissible third-row flag list with these two visible positions has an
exact binary deletion encoding. -/
theorem whiteTriangle_has_encoded_layout (c : Fin 8) (i j : ℕ) (flags : List ℕ)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hCount : flags.count 1 = 2)
    (hVisible : flags.map (· == 1) = whiteTriangleSelection (generationOuterPositions c).length i j) :
    ∃ mask, mask < 2 ^ ((generationOuterPositions c).length - 2) ∧
      generationWhiteTrianglePrice c i j mask = generationLocalPrice c 2 flags := by
  obtain ⟨mask, hMask, hEq⟩ := whiteTriangle_encode flags hFlags
  have hLength := congrArg List.length hVisible
  simp only [whiteTriangleSelection, List.length_map, List.length_range] at hLength
  refine ⟨mask, by rwa [whiteTriangle_count_false, hCount, hLength] at hMask, ?_⟩
  rw [generationWhiteTrianglePrice, ← hVisible, hEq]

end PEPSProofs.CheckerboardWhiteGeneration
