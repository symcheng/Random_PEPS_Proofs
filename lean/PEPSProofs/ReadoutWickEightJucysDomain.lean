import PEPSProofs.ReadoutWickEightJucysPacked

/-! Cover all valid eight-label codes by bounded prefix checks. -/

open scoped List

namespace PEPSProofs.ReadoutBorn

private def prefixDigits (p : ℕ) : List ℕ := [(p >>> 9) % 8, (p >>> 6) % 8, (p >>> 3) % 8, p % 8]

private def remainingDigits (p : ℕ) : List ℕ :=
  (List.range 8).filter (fun a ↦ !(prefixDigits p).contains a)

private def completeCode (p : ℕ) (tail : List ℕ) : ℕ :=
  p * 4096 + Nat.ofDigits 8 tail.reverse

private def checkJucysPrefix (test : ℕ → Bool) (p : ℕ) : Bool :=
  let rest := remainingDigits p
  if rest.length == 4 then rest.permutations'.all (fun tail ↦ test (completeCode p tail))
  else true

/-- Check all packed permutations in 64 consecutive four-digit prefixes. -/
def wickEightJucysPackedCheckBatch (test : ℕ → Bool) (block : ℕ) : Bool :=
  (List.range 64).all fun j ↦ checkJucysPrefix test (64 * block + j)

private def lastFour (s : WickEightSpin) : List ℕ := [(s 4).val, (s 5).val, (s 6).val, (s 7).val]

private theorem prefixDigits_code (s : WickEightSpin) :
    prefixDigits (wickEightPermCode s >>> 12) = [(s 0).val, (s 1).val, (s 2).val, (s 3).val] := by
  simp only [prefixDigits, ← Nat.shiftRight_add]
  change [wickEightPackedDigit (wickEightPermCode s) 0, wickEightPackedDigit (wickEightPermCode s) 1,
    wickEightPackedDigit (wickEightPermCode s) 2, wickEightPackedDigit (wickEightPermCode s) 3] = _
  have h₀ : wickEightPackedDigit (wickEightPermCode s) 0 = (s 0).val := wickEightPackedDigit_code s 0
  have h₁ : wickEightPackedDigit (wickEightPermCode s) 1 = (s 1).val := wickEightPackedDigit_code s 1
  have h₂ : wickEightPackedDigit (wickEightPermCode s) 2 = (s 2).val := wickEightPackedDigit_code s 2
  have h₃ : wickEightPackedDigit (wickEightPermCode s) 3 = (s 3).val := wickEightPackedDigit_code s 3
  rw [h₀, h₁, h₂, h₃]

private theorem lastFour_perm (s : WickEightSpin) :
    lastFour s ~ remainingDigits (wickEightPermCode s >>> 12) := by
  let p := wickEightPermCode s >>> 12
  let word := List.ofFn (fun i : Fin 8 ↦ (s i).val)
  have hword : word = prefixDigits p ++ lastFour s := by
    rw [show prefixDigits p = _ from prefixDigits_code s]
    rfl
  have hnodup : word.Nodup := List.nodup_ofFn_ofInjective (fun _ _ h ↦ s.injective (Fin.ext h))
  rw [hword, List.nodup_append] at hnodup
  refine List.perm_of_nodup_nodup_toFinset_eq hnodup.2.1 ((List.nodup_range).filter _) ?_
  ext n
  simp only [List.mem_toFinset]
  have hrem : n ∈ remainingDigits p ↔ n < 8 ∧ n ∉ prefixDigits p := by simp [remainingDigits]
  rw [hrem]
  constructor
  · intro htail
    have hi : n ∈ word := hword.symm ▸ List.mem_append_right _ htail
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hi
    exact ⟨hi ▸ (s i).isLt, fun hp ↦ hnodup.2.2 _ hp _ htail rfl⟩
  · rintro ⟨hlt, hp⟩
    have hi : n ∈ word := List.mem_ofFn.mpr ⟨s.symm ⟨n, hlt⟩, by simp⟩
    rw [hword, List.mem_append] at hi
    exact hi.resolve_left hp

private theorem packedCode_lt (s : WickEightSpin) : wickEightPermCode s < 8 ^ 8 := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 8)
    (l := List.ofFn fun i : Fin 8 ↦ (s i.rev).val) (by decide) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (s i.rev).isLt)
  simpa only [wickEightPermCode, List.length_ofFn] using h

private theorem packedCode_high_lt (s : WickEightSpin) : wickEightPermCode s >>> 12 < 4096 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
  exact packedCode_lt s

private theorem completeCode_code (s : WickEightSpin) :
    completeCode (wickEightPermCode s >>> 12) (lastFour s) = wickEightPermCode s := by
  have h := Nat.ofDigits_mod_pow_eq_ofDigits_take (p := 8) 4 (by decide)
    (List.ofFn fun i : Fin 8 ↦ (s i.rev).val) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (s i.rev).isLt)
  change wickEightPermCode s % 4096 = Nat.ofDigits 8 (lastFour s).reverse at h
  rw [completeCode, Nat.shiftRight_eq_div_pow, ← h]
  change (wickEightPermCode s / 4096) * 4096 + wickEightPermCode s % 4096 = _
  simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (wickEightPermCode s) 4096

/-- The 64 bounded prefix checks cover every actual permutation code. -/
theorem wickEightJucysPackedCheckBatch_code (test : ℕ → Bool)
    (checked : ∀ b : Fin 64, wickEightJucysPackedCheckBatch test b.val = true)
    (s : WickEightSpin) : test (wickEightPermCode s) = true := by
  let p := wickEightPermCode s >>> 12
  have hfit : p < 4096 := packedCode_high_lt s
  let b : Fin 64 := ⟨p / 64, by omega⟩
  have h := checked b
  unfold wickEightJucysPackedCheckBatch at h
  have hlow := List.all_eq_true.mp h (p % 64) (List.mem_range.mpr (by omega))
  have he : 64 * b.val + p % 64 = p := by dsimp [b]; omega
  rw [he] at hlow
  have hperm : lastFour s ~ remainingDigits p := lastFour_perm s
  have hsize : (remainingDigits p).length = 4 := hperm.length_eq.symm
  unfold checkJucysPrefix at hlow
  simp only [hsize, beq_self_eq_true, ite_true] at hlow
  have ht := List.all_eq_true.mp hlow (lastFour s) (List.mem_permutations'.mpr hperm)
  simpa only [p, completeCode_code] using ht

end PEPSProofs.ReadoutBorn
