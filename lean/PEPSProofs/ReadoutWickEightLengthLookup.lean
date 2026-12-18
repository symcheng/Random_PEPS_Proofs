import PEPSProofs.ReadoutWickEightPackedLength
import PEPSProofs.ReadoutWickEightLengthLookupData

/-! Certified prefix lookup for the dense table of eight-label Cayley lengths. -/

open scoped List

namespace PEPSProofs.ReadoutBorn

private def lengthBucket (p : ℕ) : ℕ :=
  let a := wickEightLengthBucketData.getD (p >>> 9) #[]
  let b := a.getD ((p >>> 6) % 8) #[]
  let c := b.getD ((p >>> 3) % 8) #[]
  c.getD (p % 8) 0

private def orderedPairCount (a b : ℕ) : ℕ := if b < a then 1 else 0

private def tailRankImages (a b c d : ℕ) : ℕ :=
  6 * (orderedPairCount a b + orderedPairCount a c + orderedPairCount a d) +
    2 * (orderedPairCount b c + orderedPairCount b d) + orderedPairCount c d

private def tailRank (code : ℕ) : ℕ :=
  tailRankImages (wickEightPackedDigit code 4) (wickEightPackedDigit code 5)
    (wickEightPackedDigit code 6) (wickEightPackedDigit code 7)

/-- Read the Cayley length of a valid big-endian eight-label permutation code. -/
def wickEightPackedLengthLookup (code : ℕ) : ℕ :=
  (lengthBucket (code >>> 12) >>> (3 * tailRank code)) % 8

private def prefixDigits (p : ℕ) : List ℕ := [(p >>> 9) % 8, (p >>> 6) % 8, (p >>> 3) % 8, p % 8]

private def remainingDigits (p : ℕ) : List ℕ :=
  (List.range 8).filter (fun a ↦ !(prefixDigits p).contains a)

private def completeCode (p : ℕ) (tail : List ℕ) : ℕ :=
  p * 4096 + Nat.ofDigits 8 tail.reverse

private def checkLookupPrefix (p : ℕ) : Bool :=
  let rest := remainingDigits p
  if rest.length == 4 then rest.permutations'.all fun tail ↦
    let code := completeCode p tail
    wickEightPackedLengthLookup code == wickEightPackedLength code
  else true

private def checkLookupBlock (block : ℕ) : Bool :=
  (List.range 64).all fun j ↦ checkLookupPrefix (64 * block + j)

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

section TableChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 0

-- Check each block separately to bound the size of a kernel reduction.
private theorem checkBlock00 : checkLookupBlock 0 = true := by decide +kernel
private theorem checkBlock01 : checkLookupBlock 1 = true := by decide +kernel
private theorem checkBlock02 : checkLookupBlock 2 = true := by decide +kernel
private theorem checkBlock03 : checkLookupBlock 3 = true := by decide +kernel
private theorem checkBlock04 : checkLookupBlock 4 = true := by decide +kernel
private theorem checkBlock05 : checkLookupBlock 5 = true := by decide +kernel
private theorem checkBlock06 : checkLookupBlock 6 = true := by decide +kernel
private theorem checkBlock07 : checkLookupBlock 7 = true := by decide +kernel
private theorem checkBlock08 : checkLookupBlock 8 = true := by decide +kernel
private theorem checkBlock09 : checkLookupBlock 9 = true := by decide +kernel
private theorem checkBlock10 : checkLookupBlock 10 = true := by decide +kernel
private theorem checkBlock11 : checkLookupBlock 11 = true := by decide +kernel
private theorem checkBlock12 : checkLookupBlock 12 = true := by decide +kernel
private theorem checkBlock13 : checkLookupBlock 13 = true := by decide +kernel
private theorem checkBlock14 : checkLookupBlock 14 = true := by decide +kernel
private theorem checkBlock15 : checkLookupBlock 15 = true := by decide +kernel
private theorem checkBlock16 : checkLookupBlock 16 = true := by decide +kernel
private theorem checkBlock17 : checkLookupBlock 17 = true := by decide +kernel
private theorem checkBlock18 : checkLookupBlock 18 = true := by decide +kernel
private theorem checkBlock19 : checkLookupBlock 19 = true := by decide +kernel
private theorem checkBlock20 : checkLookupBlock 20 = true := by decide +kernel
private theorem checkBlock21 : checkLookupBlock 21 = true := by decide +kernel
private theorem checkBlock22 : checkLookupBlock 22 = true := by decide +kernel
private theorem checkBlock23 : checkLookupBlock 23 = true := by decide +kernel
private theorem checkBlock24 : checkLookupBlock 24 = true := by decide +kernel
private theorem checkBlock25 : checkLookupBlock 25 = true := by decide +kernel
private theorem checkBlock26 : checkLookupBlock 26 = true := by decide +kernel
private theorem checkBlock27 : checkLookupBlock 27 = true := by decide +kernel
private theorem checkBlock28 : checkLookupBlock 28 = true := by decide +kernel
private theorem checkBlock29 : checkLookupBlock 29 = true := by decide +kernel
private theorem checkBlock30 : checkLookupBlock 30 = true := by decide +kernel
private theorem checkBlock31 : checkLookupBlock 31 = true := by decide +kernel
private theorem checkBlock32 : checkLookupBlock 32 = true := by decide +kernel
private theorem checkBlock33 : checkLookupBlock 33 = true := by decide +kernel
private theorem checkBlock34 : checkLookupBlock 34 = true := by decide +kernel
private theorem checkBlock35 : checkLookupBlock 35 = true := by decide +kernel
private theorem checkBlock36 : checkLookupBlock 36 = true := by decide +kernel
private theorem checkBlock37 : checkLookupBlock 37 = true := by decide +kernel
private theorem checkBlock38 : checkLookupBlock 38 = true := by decide +kernel
private theorem checkBlock39 : checkLookupBlock 39 = true := by decide +kernel
private theorem checkBlock40 : checkLookupBlock 40 = true := by decide +kernel
private theorem checkBlock41 : checkLookupBlock 41 = true := by decide +kernel
private theorem checkBlock42 : checkLookupBlock 42 = true := by decide +kernel
private theorem checkBlock43 : checkLookupBlock 43 = true := by decide +kernel
private theorem checkBlock44 : checkLookupBlock 44 = true := by decide +kernel
private theorem checkBlock45 : checkLookupBlock 45 = true := by decide +kernel
private theorem checkBlock46 : checkLookupBlock 46 = true := by decide +kernel
private theorem checkBlock47 : checkLookupBlock 47 = true := by decide +kernel
private theorem checkBlock48 : checkLookupBlock 48 = true := by decide +kernel
private theorem checkBlock49 : checkLookupBlock 49 = true := by decide +kernel
private theorem checkBlock50 : checkLookupBlock 50 = true := by decide +kernel
private theorem checkBlock51 : checkLookupBlock 51 = true := by decide +kernel
private theorem checkBlock52 : checkLookupBlock 52 = true := by decide +kernel
private theorem checkBlock53 : checkLookupBlock 53 = true := by decide +kernel
private theorem checkBlock54 : checkLookupBlock 54 = true := by decide +kernel
private theorem checkBlock55 : checkLookupBlock 55 = true := by decide +kernel
private theorem checkBlock56 : checkLookupBlock 56 = true := by decide +kernel
private theorem checkBlock57 : checkLookupBlock 57 = true := by decide +kernel
private theorem checkBlock58 : checkLookupBlock 58 = true := by decide +kernel
private theorem checkBlock59 : checkLookupBlock 59 = true := by decide +kernel
private theorem checkBlock60 : checkLookupBlock 60 = true := by decide +kernel
private theorem checkBlock61 : checkLookupBlock 61 = true := by decide +kernel
private theorem checkBlock62 : checkLookupBlock 62 = true := by decide +kernel
private theorem checkBlock63 : checkLookupBlock 63 = true := by decide +kernel

private theorem checkLookupBlock_valid (b : Fin 64) : checkLookupBlock b.val = true := by
  fin_cases b
  · exact checkBlock00
  · exact checkBlock01
  · exact checkBlock02
  · exact checkBlock03
  · exact checkBlock04
  · exact checkBlock05
  · exact checkBlock06
  · exact checkBlock07
  · exact checkBlock08
  · exact checkBlock09
  · exact checkBlock10
  · exact checkBlock11
  · exact checkBlock12
  · exact checkBlock13
  · exact checkBlock14
  · exact checkBlock15
  · exact checkBlock16
  · exact checkBlock17
  · exact checkBlock18
  · exact checkBlock19
  · exact checkBlock20
  · exact checkBlock21
  · exact checkBlock22
  · exact checkBlock23
  · exact checkBlock24
  · exact checkBlock25
  · exact checkBlock26
  · exact checkBlock27
  · exact checkBlock28
  · exact checkBlock29
  · exact checkBlock30
  · exact checkBlock31
  · exact checkBlock32
  · exact checkBlock33
  · exact checkBlock34
  · exact checkBlock35
  · exact checkBlock36
  · exact checkBlock37
  · exact checkBlock38
  · exact checkBlock39
  · exact checkBlock40
  · exact checkBlock41
  · exact checkBlock42
  · exact checkBlock43
  · exact checkBlock44
  · exact checkBlock45
  · exact checkBlock46
  · exact checkBlock47
  · exact checkBlock48
  · exact checkBlock49
  · exact checkBlock50
  · exact checkBlock51
  · exact checkBlock52
  · exact checkBlock53
  · exact checkBlock54
  · exact checkBlock55
  · exact checkBlock56
  · exact checkBlock57
  · exact checkBlock58
  · exact checkBlock59
  · exact checkBlock60
  · exact checkBlock61
  · exact checkBlock62
  · exact checkBlock63

end TableChecks

private theorem checkLookupPrefix_valid (p : ℕ) (hp : p < 4096) : checkLookupPrefix p = true := by
  let b : Fin 64 := ⟨p / 64, by omega⟩
  have h := checkLookupBlock_valid b
  change ((List.range 64).all fun j ↦ checkLookupPrefix (64 * b.val + j)) = true at h
  have ht := List.all_eq_true.mp h (p % 64) (List.mem_range.mpr (by omega))
  have he : 64 * b.val + p % 64 = p := by dsimp [b]; omega
  simpa only [he] using ht

/-- The dense lookup returns the Cayley length of every actual permutation code. -/
theorem wickEightPackedLengthLookup_code (s : WickEightSpin) :
    wickEightPackedLengthLookup (wickEightPermCode s) = wickSpinLength s := by
  let p := wickEightPermCode s >>> 12
  have hperm : lastFour s ~ remainingDigits p := lastFour_perm s
  have hsize : (remainingDigits p).length = 4 := hperm.length_eq.symm
  have hh := checkLookupPrefix_valid p (packedCode_high_lt s)
  unfold checkLookupPrefix at hh
  simp only [hsize, beq_self_eq_true, ite_true] at hh
  have hc := beq_iff_eq.mp (List.all_eq_true.mp hh (lastFour s) (List.mem_permutations'.mpr hperm))
  change wickEightPackedLengthLookup (completeCode p (lastFour s)) =
    wickEightPackedLength (completeCode p (lastFour s)) at hc
  simpa only [p, completeCode_code, wickEightPackedLength_code] using hc

private def firstFourCode (a b c d : ℕ) : ℕ := ((a * 8 + b) * 8 + c) * 8 + d

private theorem packedPrefix_eq_firstFourCode (s : WickEightSpin) :
    wickEightPermCode s >>> 12 = firstFourCode (s 0).val (s 1).val (s 2).val (s 3).val := by
  let word := List.ofFn fun i : Fin 8 ↦ (s i.rev).val
  have hn : ∀ x ∈ word, x < 8 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (s i.rev).isLt
  rw [Nat.shiftRight_eq_div_pow]
  change Nat.ofDigits 8 word / 8 ^ 4 = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) word hn]
  change Nat.ofDigits 8 [(s 3).val, (s 2).val, (s 1).val, (s 0).val] = _
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero, firstFourCode]
  omega

private def lengthLookupImages (image : ℕ → ℕ) : ℕ :=
  let p := firstFourCode (image 0) (image 1) (image 2) (image 3)
  let rank := tailRankImages (image 4) (image 5) (image 6) (image 7)
  (lengthBucket p >>> (3 * rank)) % 8

private theorem lengthLookupImages_code (s : WickEightSpin) (image : ℕ → ℕ)
    (h : ∀ i : Fin 8, image i.val = (s i).val) :
    lengthLookupImages image = wickEightPackedLengthLookup (wickEightPermCode s) := by
  let code := wickEightPermCode s
  have hd (i : Fin 8) : image i.val = wickEightPackedDigit code i.val :=
    (h i).trans (wickEightPackedDigit_code s i).symm
  have h₀ : image 0 = (s 0).val := h 0
  have h₁ : image 1 = (s 1).val := h 1
  have h₂ : image 2 = (s 2).val := h 2
  have h₃ : image 3 = (s 3).val := h 3
  have h₄ : image 4 = wickEightPackedDigit code 4 := hd 4
  have h₅ : image 5 = wickEightPackedDigit code 5 := hd 5
  have h₆ : image 6 = wickEightPackedDigit code 6 := hd 6
  have h₇ : image 7 = wickEightPackedDigit code 7 := hd 7
  unfold lengthLookupImages wickEightPackedLengthLookup tailRank
  rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, packedPrefix_eq_firstFourCode]

/-- Compute a relative Cayley length from a cached inverse code and the target code. -/
def wickEightPackedDistanceLookupFromInverse (inverseLeft right : ℕ) : ℕ :=
  lengthLookupImages (fun i ↦ wickEightPackedDigit inverseLeft (wickEightPackedDigit right i))

theorem wickEightPackedDistanceLookupFromInverse_code (s t : WickEightSpin) :
    wickEightPackedDistanceLookupFromInverse (wickEightPermCode s.symm) (wickEightPermCode t) =
      wickSpinDistance s t := by
  unfold wickEightPackedDistanceLookupFromInverse wickSpinDistance
  rw [lengthLookupImages_code (s⁻¹ * t), wickEightPackedLengthLookup_code]
  intro i
  rw [wickEightPackedDigit_code t i, wickEightPackedDigit_code s.symm (t i)]
  rfl


example : wickEightPackedLengthLookup 342391 = 0 := by decide +kernel
example : wickEightPackedLengthLookup 2739128 = 7 := by decide +kernel

end PEPSProofs.ReadoutBorn
