import PEPSProofs.ReadoutWickEightOrbits
import Mathlib.Data.Nat.Digits.Lemmas

/-! Packed base-eight arithmetic for the integer Wick certificate. -/

namespace PEPSProofs.ReadoutBorn

/-- Read one three-bit digit in the big-endian eight-label code. -/
def wickEightPackedDigit (code i : ℕ) : ℕ := (code >>> (3 * (7 - i))) % 8

/-- At each of the eight positions, decoding returns the original permutation value. -/
theorem wickEightPackedDigit_code (s : WickEightSpin) (i : Fin 8) :
    wickEightPackedDigit (wickEightPermCode s) i.val = (s i).val := by
  let word := List.ofFn fun a : Fin 8 ↦ (s a.rev).val
  have hsmall : ∀ a ∈ word, a < 8 := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (s j.rev).isLt
  have hd : 7 - i.val < word.length := by simp [word]; omega
  have hrev : (⟨7 - i.val, by omega⟩ : Fin 8).rev = i := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have hhead : (word.drop (7 - i.val)).head! = (s i).val := by
    apply List.head!_of_head?
    rw [List.head?_drop, List.getElem?_eq_getElem hd]
    simp only [word, List.getElem_ofFn, hrev]
  unfold wickEightPackedDigit wickEightPermCode
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  change Nat.ofDigits 8 word / 8 ^ (7 - i.val) % 8 = (s i).val
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) word hsmall,
    Nat.ofDigits_mod_eq_head!, hhead, Nat.mod_eq_of_lt (s i).isLt]

/-- Stop following a cycle once a smaller label is found. -/
private def isMinimumAlong (next : ℕ → ℕ) (lower : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, current => decide (lower ≤ current) && isMinimumAlong next lower n (next current)

private theorem isMinimumAlong_eq_true (next : ℕ → ℕ) (lower n current : ℕ) :
    isMinimumAlong next lower n current = true ↔ ∀ j < n, lower ≤ (next^[j]) current := by
  induction n generalizing current with
  | zero => simp [isMinimumAlong]
  | succ n ih =>
    rw [isMinimumAlong, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hzero, hrest⟩ j hj
      cases j with
      | zero => exact hzero
      | succ j => simpa only [Function.iterate_succ_apply] using hrest j (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun j hj ↦ ?_⟩
      rw [← Function.iterate_succ_apply]
      exact h (j + 1) (by omega)

/-- Count every moved label except the minimum of its cycle. All runtime checks
use natural arithmetic, with a fixed traversal bound of eight labels. -/
private def packedFunctionLength (next : ℕ → ℕ) : ℕ :=
  (List.finRange 8).countP fun i ↦ next i.val != i.val && !(isMinimumAlong next i.val 8 i.val)

private theorem finRange_countP_eq_card {n : ℕ} (test : Fin n → Bool) :
    (List.finRange n).countP test = (Finset.univ.filter fun a ↦ test a = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter test),
    List.toFinset_filter]
  congr 1
  ext a
  simp

private theorem packedFunctionLength_eq (next : ℕ → ℕ) (s : WickEightSpin)
    (h : ∀ i : Fin 8, next i.val = (s i).val) : packedFunctionLength next = wickSpinLength s := by
  have hiter (n : ℕ) (i : Fin 8) : (next^[n]) i.val = (((s : Fin 8 → Fin 8)^[n]) i).val := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply, h, ih]
  have hcycle (i : Fin 8) : isMinimumAlong next i.val 8 i.val = true ↔
      ∀ k : Fin 8, i ≤ (((s : Fin 8 → Fin 8)^[k.val]) i) := by
    rw [isMinimumAlong_eq_true]
    simp_rw [hiter]
    exact ⟨fun hi j ↦ hi j.val j.isLt, fun hi j hj ↦ hi ⟨j,hj⟩⟩
  let moved := Finset.univ.filter fun i : Fin 8 ↦ s i ≠ i
  have hsub : wickEightCycleStarts s ⊆ moved := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  rw [← wickEightLength_eq, wickEightLength, packedFunctionLength, finRange_countP_eq_card]
  change _ = moved.card - (wickEightCycleStarts s).card
  rw [← Finset.inter_eq_left.mpr hsub, ← Finset.card_sdiff]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, moved, wickEightCycleStarts,
    Bool.and_eq_true, bne_iff_ne, h, ne_eq]
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  simp only [ne_eq, hcycle i, ← Fin.ext_iff]
  exact and_congr_right fun hm ↦ by simp [hm]

/-- Cayley length computed directly from one packed spin. -/
def wickEightPackedLength (code : ℕ) : ℕ := packedFunctionLength (wickEightPackedDigit code)

theorem wickEightPackedLength_code (s : WickEightSpin) :
    wickEightPackedLength (wickEightPermCode s) = wickSpinLength s :=
  packedFunctionLength_eq _ s (wickEightPackedDigit_code s)

/-- The left inverse is packed once per row, then each distance needs only digit reads. -/
def wickEightPackedDistanceFromInverse (inverseLeft right : ℕ) : ℕ :=
  packedFunctionLength (fun i ↦ wickEightPackedDigit inverseLeft (wickEightPackedDigit right i))

theorem wickEightPackedDistanceFromInverse_code (s t : WickEightSpin) :
    wickEightPackedDistanceFromInverse (wickEightPermCode s.symm) (wickEightPermCode t) =
      wickSpinDistance s t := by
  apply packedFunctionLength_eq _ (s⁻¹ * t)
  intro i
  rw [wickEightPackedDigit_code t i, wickEightPackedDigit_code s.symm (t i)]
  rfl

/-- Pack a table of eight labels, with entry zero as the high digit. -/
def wickEightPack (table : ℕ → ℕ) : ℕ :=
  Nat.ofDigits 8 (List.ofFn fun i : Fin 8 ↦ table i.rev.val)

theorem wickEightPack_eq (s : WickEightSpin) (table : ℕ → ℕ)
    (h : ∀ i : Fin 8, table i.val = (s i).val) : wickEightPack table = wickEightPermCode s := by
  unfold wickEightPack wickEightPermCode
  congr 1
  exact congrArg List.ofFn (funext fun i ↦ h i.rev)

private def packedPreimage (code label : ℕ) : ℕ :=
  ((List.finRange 8).find? fun i ↦ wickEightPackedDigit code i.val == label).elim 0 Fin.val

private theorem packedPreimage_code (s : WickEightSpin) (j : Fin 8) :
    packedPreimage (wickEightPermCode s) j.val = (s.symm j).val := by
  let f (i : Fin 8) := wickEightPackedDigit (wickEightPermCode s) i.val == j.val
  have hsome : ((List.finRange 8).find? f).isSome = true := List.find?_isSome.mpr
    ⟨s.symm j, List.mem_finRange _, by simp [f, wickEightPackedDigit_code]⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have he : s i = j := Fin.ext (by simpa only [f, wickEightPackedDigit_code, beq_iff_eq] using List.find?_some hi)
  change ((List.finRange 8).find? f).elim 0 Fin.val = _
  rw [hi]
  exact congrArg Fin.val (s.eq_symm_apply.mpr he)

/-- Invert a packed permutation by eight bounded lookups. -/
def wickEightPackedInverse (code : ℕ) : ℕ := wickEightPack (packedPreimage code)

theorem wickEightPackedInverse_code (s : WickEightSpin) :
    wickEightPackedInverse (wickEightPermCode s) = wickEightPermCode s.symm :=
  wickEightPack_eq s.symm _ (packedPreimage_code s)

/-- Cayley distance between the two packed spins in the given order. -/
def wickEightPackedDistance (left right : ℕ) : ℕ :=
  wickEightPackedDistanceFromInverse (wickEightPackedInverse left) right

theorem wickEightPackedDistance_code (s t : WickEightSpin) :
    wickEightPackedDistance (wickEightPermCode s) (wickEightPermCode t) = wickSpinDistance s t := by
  rw [wickEightPackedDistance, wickEightPackedInverse_code, wickEightPackedDistanceFromInverse_code]

-- Identity, a transposition and an eight-cycle, encoded as 01234567, 10234567 and 12345670 in base eight.
example : wickEightPackedDigit 342391 0 = 0 ∧ wickEightPackedDigit 342391 7 = 7 := by decide +kernel
example : wickEightPackedLength 342391 = 0 ∧ wickEightPackedLength 2739128 = 7 := by decide +kernel
example : wickEightPackedDistance 342391 2177399 = 1 := by decide +kernel
example : wickEightPackedDistance 2739128 2739128 = 0 := by decide +kernel

end PEPSProofs.ReadoutBorn
