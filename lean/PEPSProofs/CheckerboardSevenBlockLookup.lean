import PEPSProofs.CheckerboardSevenBlockKernel
import PEPSProofs.ReadoutWickEightLengthLookup

/-! Check every 72-bit bucket against the proved eight-label Cayley lookup.
No injectivity or permutation hypothesis is needed for the lookup comparison. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

private def packedBucket (p : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight packedData (Nat.mul 72 p)) 4722366482869645213696

private def tableBucket (p : ℕ) : ℕ :=
  let a := wickEightLengthBucketData.getD (p >>> 9) #[]
  let b := a.getD ((p >>> 6) % 8) #[]
  let c := b.getD ((p >>> 3) % 8) #[]
  c.getD (p % 8) 0

private def bucketCheck (b : ℕ) : Bool :=
  (List.range 64).all fun j ↦ packedBucket (64 * b + j) == tableBucket (64 * b + j)

section BucketChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem bucketCheck00 : bucketCheck 0 = true := by decide +kernel
private theorem bucketCheck01 : bucketCheck 1 = true := by decide +kernel
private theorem bucketCheck02 : bucketCheck 2 = true := by decide +kernel
private theorem bucketCheck03 : bucketCheck 3 = true := by decide +kernel
private theorem bucketCheck04 : bucketCheck 4 = true := by decide +kernel
private theorem bucketCheck05 : bucketCheck 5 = true := by decide +kernel
private theorem bucketCheck06 : bucketCheck 6 = true := by decide +kernel
private theorem bucketCheck07 : bucketCheck 7 = true := by decide +kernel
private theorem bucketCheck08 : bucketCheck 8 = true := by decide +kernel
private theorem bucketCheck09 : bucketCheck 9 = true := by decide +kernel
private theorem bucketCheck10 : bucketCheck 10 = true := by decide +kernel
private theorem bucketCheck11 : bucketCheck 11 = true := by decide +kernel
private theorem bucketCheck12 : bucketCheck 12 = true := by decide +kernel
private theorem bucketCheck13 : bucketCheck 13 = true := by decide +kernel
private theorem bucketCheck14 : bucketCheck 14 = true := by decide +kernel
private theorem bucketCheck15 : bucketCheck 15 = true := by decide +kernel
private theorem bucketCheck16 : bucketCheck 16 = true := by decide +kernel
private theorem bucketCheck17 : bucketCheck 17 = true := by decide +kernel
private theorem bucketCheck18 : bucketCheck 18 = true := by decide +kernel
private theorem bucketCheck19 : bucketCheck 19 = true := by decide +kernel
private theorem bucketCheck20 : bucketCheck 20 = true := by decide +kernel
private theorem bucketCheck21 : bucketCheck 21 = true := by decide +kernel
private theorem bucketCheck22 : bucketCheck 22 = true := by decide +kernel
private theorem bucketCheck23 : bucketCheck 23 = true := by decide +kernel
private theorem bucketCheck24 : bucketCheck 24 = true := by decide +kernel
private theorem bucketCheck25 : bucketCheck 25 = true := by decide +kernel
private theorem bucketCheck26 : bucketCheck 26 = true := by decide +kernel
private theorem bucketCheck27 : bucketCheck 27 = true := by decide +kernel
private theorem bucketCheck28 : bucketCheck 28 = true := by decide +kernel
private theorem bucketCheck29 : bucketCheck 29 = true := by decide +kernel
private theorem bucketCheck30 : bucketCheck 30 = true := by decide +kernel
private theorem bucketCheck31 : bucketCheck 31 = true := by decide +kernel
private theorem bucketCheck32 : bucketCheck 32 = true := by decide +kernel
private theorem bucketCheck33 : bucketCheck 33 = true := by decide +kernel
private theorem bucketCheck34 : bucketCheck 34 = true := by decide +kernel
private theorem bucketCheck35 : bucketCheck 35 = true := by decide +kernel
private theorem bucketCheck36 : bucketCheck 36 = true := by decide +kernel
private theorem bucketCheck37 : bucketCheck 37 = true := by decide +kernel
private theorem bucketCheck38 : bucketCheck 38 = true := by decide +kernel
private theorem bucketCheck39 : bucketCheck 39 = true := by decide +kernel
private theorem bucketCheck40 : bucketCheck 40 = true := by decide +kernel
private theorem bucketCheck41 : bucketCheck 41 = true := by decide +kernel
private theorem bucketCheck42 : bucketCheck 42 = true := by decide +kernel
private theorem bucketCheck43 : bucketCheck 43 = true := by decide +kernel
private theorem bucketCheck44 : bucketCheck 44 = true := by decide +kernel
private theorem bucketCheck45 : bucketCheck 45 = true := by decide +kernel
private theorem bucketCheck46 : bucketCheck 46 = true := by decide +kernel
private theorem bucketCheck47 : bucketCheck 47 = true := by decide +kernel
private theorem bucketCheck48 : bucketCheck 48 = true := by decide +kernel
private theorem bucketCheck49 : bucketCheck 49 = true := by decide +kernel
private theorem bucketCheck50 : bucketCheck 50 = true := by decide +kernel
private theorem bucketCheck51 : bucketCheck 51 = true := by decide +kernel
private theorem bucketCheck52 : bucketCheck 52 = true := by decide +kernel
private theorem bucketCheck53 : bucketCheck 53 = true := by decide +kernel
private theorem bucketCheck54 : bucketCheck 54 = true := by decide +kernel
private theorem bucketCheck55 : bucketCheck 55 = true := by decide +kernel
private theorem bucketCheck56 : bucketCheck 56 = true := by decide +kernel
private theorem bucketCheck57 : bucketCheck 57 = true := by decide +kernel
private theorem bucketCheck58 : bucketCheck 58 = true := by decide +kernel
private theorem bucketCheck59 : bucketCheck 59 = true := by decide +kernel
private theorem bucketCheck60 : bucketCheck 60 = true := by decide +kernel
private theorem bucketCheck61 : bucketCheck 61 = true := by decide +kernel
private theorem bucketCheck62 : bucketCheck 62 = true := by decide +kernel
private theorem bucketCheck63 : bucketCheck 63 = true := by decide +kernel

private theorem bucketCheck_valid (b : Fin 64) : bucketCheck b.val = true := by
  fin_cases b
  · exact bucketCheck00
  · exact bucketCheck01
  · exact bucketCheck02
  · exact bucketCheck03
  · exact bucketCheck04
  · exact bucketCheck05
  · exact bucketCheck06
  · exact bucketCheck07
  · exact bucketCheck08
  · exact bucketCheck09
  · exact bucketCheck10
  · exact bucketCheck11
  · exact bucketCheck12
  · exact bucketCheck13
  · exact bucketCheck14
  · exact bucketCheck15
  · exact bucketCheck16
  · exact bucketCheck17
  · exact bucketCheck18
  · exact bucketCheck19
  · exact bucketCheck20
  · exact bucketCheck21
  · exact bucketCheck22
  · exact bucketCheck23
  · exact bucketCheck24
  · exact bucketCheck25
  · exact bucketCheck26
  · exact bucketCheck27
  · exact bucketCheck28
  · exact bucketCheck29
  · exact bucketCheck30
  · exact bucketCheck31
  · exact bucketCheck32
  · exact bucketCheck33
  · exact bucketCheck34
  · exact bucketCheck35
  · exact bucketCheck36
  · exact bucketCheck37
  · exact bucketCheck38
  · exact bucketCheck39
  · exact bucketCheck40
  · exact bucketCheck41
  · exact bucketCheck42
  · exact bucketCheck43
  · exact bucketCheck44
  · exact bucketCheck45
  · exact bucketCheck46
  · exact bucketCheck47
  · exact bucketCheck48
  · exact bucketCheck49
  · exact bucketCheck50
  · exact bucketCheck51
  · exact bucketCheck52
  · exact bucketCheck53
  · exact bucketCheck54
  · exact bucketCheck55
  · exact bucketCheck56
  · exact bucketCheck57
  · exact bucketCheck58
  · exact bucketCheck59
  · exact bucketCheck60
  · exact bucketCheck61
  · exact bucketCheck62
  · exact bucketCheck63

end BucketChecks

private theorem packedBucket_eq (p : ℕ) (hp : p < 4096) : packedBucket p = tableBucket p := by
  have h := bucketCheck_valid ⟨p / 64, by omega⟩
  change ((List.range 64).all fun j ↦
    packedBucket (64 * (p / 64) + j) == tableBucket (64 * (p / 64) + j)) = true at h
  have ht := List.all_eq_true.mp h (p % 64) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using beq_iff_eq.mp ht

private theorem ordCode_eq (a b : ℕ) : ordCode a b = if b < a then 1 else 0 := by
  change 1 - (1 - (a - b)) = _
  split <;> omega

private theorem imgCode_lt (l r i : ℕ) : imgCode l r i < 8 :=
  Nat.mod_lt _ (by decide : 0 < 8)

/-- The bit-packed distance agrees with the original lookup for arbitrary inputs. -/
theorem fastCayley_eq (l r : ℕ) : fastCayley l r = wickEightPackedDistanceLookupFromInverse l r := by
  let f := imgCode l r
  let p := 8 * (8 * (8 * f 0 + f 1) + f 2) + f 3
  have hp : p < 4096 := by
    have h₀ : f 0 < 8 := imgCode_lt l r 0
    have h₁ : f 1 < 8 := imgCode_lt l r 1
    have h₂ : f 2 < 8 := imgCode_lt l r 2
    have h₃ : f 3 < 8 := imgCode_lt l r 3
    unfold p
    omega
  change (packedBucket p >>> (3 * (6 * (ordCode (f 4) (f 5) + ordCode (f 4) (f 6) +
    ordCode (f 4) (f 7)) + 2 * (ordCode (f 5) (f 6) + ordCode (f 5) (f 7)) +
    ordCode (f 6) (f 7)))) % 8 = _
  rw [packedBucket_eq p hp]
  simp only [p, Nat.mul_comm 8, ordCode_eq]
  rfl

#print axioms fastCayley_eq

end PEPSProofs.ReadoutBorn.CheckerboardSeven
