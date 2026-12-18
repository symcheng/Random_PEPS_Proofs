import PEPSProofs.ReadoutWickEightJucysStep
import PEPSProofs.ReadoutWickEightPackedLength
import Mathlib.Data.List.Indexes
import Mathlib.Data.Nat.Size

/-! Bounded integer evaluation of one Jucys–Murphy factor on packed spins. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def packedPlace (i : ℕ) : ℕ := 3 * (7 - i)

/-- Swap two input positions without decoding and repacking the entire spin. -/
def wickEightPackedSwapPositions (code i j : ℕ) : ℕ :=
  if i = j then code else
    let a := wickEightPackedDigit code i
    let b := wickEightPackedDigit code j
    code - (a <<< packedPlace i) - (b <<< packedPlace j) +
      (b <<< packedPlace i) + (a <<< packedPlace j)

private theorem wickPackedCode_as_sum (s : WickEightSpin) :
    wickEightPermCode s = ∑ i : Fin 8, (s i).val * 8 ^ (7 - i.val) := by
  calc
    wickEightPermCode s = ∑ i : Fin 8, (s i.rev).val * 8 ^ i.val := by
      unfold wickEightPermCode
      rw [Nat.ofDigits_eq_sum_mapIdx]
      simp only [List.mapIdx_eq_ofFn, List.get_ofFn, List.length_ofFn, Fin.val_cast, List.sum_ofFn]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    _ = ∑ i : Fin 8, (s i.rev.rev).val * 8 ^ i.rev.val :=
      (Equiv.sum_comp Fin.revPerm (fun i : Fin 8 ↦ (s i.rev).val * 8 ^ i.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.rev_rev, Fin.val_rev]
      rw [show 8 - (i.val + 1) = 7 - i.val by omega]

/-- Swapping input positions is right multiplication by the corresponding transposition. -/
theorem wickEightPackedSwapPositions_code (s : WickEightSpin) (i j : Fin 8) :
    wickEightPackedSwapPositions (wickEightPermCode s) i.val j.val =
      wickEightPermCode (s * Equiv.swap i j) := by
  by_cases hij : i = j
  · subst j
    simp [wickEightPackedSwapPositions, ← Equiv.Perm.one_def]
  have hv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  let r := s * Equiv.swap i j
  let rest : Finset (Fin 8) := ({i,j} : Finset (Fin 8))ᶜ
  let term := fun (p : WickEightSpin) (k : Fin 8) ↦ (p k).val * 8 ^ (7 - k.val)
  have hsplit (p : WickEightSpin) :
      wickEightPermCode p = (∑ k ∈ rest, term p k) + term p i + term p j := by
    rw [wickPackedCode_as_sum, ← Finset.sum_add_sum_compl ({i,j} : Finset (Fin 8)), Finset.sum_pair hij]
    change term p i + term p j + (∑ k ∈ rest, term p k) = _
    ac_rfl
  have hrest : (∑ k ∈ rest, term r k) = ∑ k ∈ rest, term s k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa only [rest, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, not_or] using hk
    simp only [term, r, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2]
  have hri : term r i = (s j).val * 8 ^ (7 - i.val) := by
    simp [term, r]
  have hrj : term r j = (s i).val * 8 ^ (7 - j.val) := by
    simp [term, r]
  simp only [wickEightPackedSwapPositions, ite_eq_right hv, wickEightPackedDigit_code,
    packedPlace, Nat.shiftLeft_eq_mul_pow, pow_mul]
  change wickEightPermCode s - term s i - term s j + (s j).val * 8 ^ (7 - i.val) +
    (s i).val * 8 ^ (7 - j.val) = wickEightPermCode r
  rw [hsplit s, hsplit r, hrest, hri, hrj]
  omega

/-- Each valid four-digit prefix carries six words with four consecutive tail ranks
in each word. A rank stores the first channel below the second channel. -/
structure WickJucysPackedPairTable where
  firstBits : ℕ
  secondBits : ℕ
  buckets : Array (Array (Array (Array (Array ℕ))))

private def packedRankLess (a b : ℕ) : ℕ := if b < a then 1 else 0

private def packedTailRank (code : ℕ) : ℕ :=
  let a := wickEightPackedDigit code 4
  let b := wickEightPackedDigit code 5
  let c := wickEightPackedDigit code 6
  let d := wickEightPackedDigit code 7
  6 * (packedRankLess a b + packedRankLess a c + packedRankLess a d) +
    2 * (packedRankLess b c + packedRankLess b d) + packedRankLess c d

/-- Decode both channels from the same prefix bucket and tail rank. -/
def wickEightJucysPackedRead (table : WickJucysPackedPairTable) (code : ℕ) : ℕ × ℕ :=
  let a := table.buckets.getD (wickEightPackedDigit code 0) #[]
  let b := a.getD (wickEightPackedDigit code 1) #[]
  let c := b.getD (wickEightPackedDigit code 2) #[]
  let bucket := c.getD (wickEightPackedDigit code 3) #[]
  let rank := packedTailRank code
  let word := bucket.getD (rank / 4) 0
  let shifted := word >>> ((table.firstBits + table.secondBits) * (rank % 4))
  (shifted % (1 <<< table.firstBits), (shifted >>> table.firstBits) % (1 <<< table.secondBits))

/-- Apply the factor with distinguished position `7 - n` and `n` later positions. -/
def wickEightJucysPackedStage (prior : WickJucysPackedPairTable) (n code : ℕ) : ℕ × ℕ :=
  let v := wickEightJucysPackedRead prior code
  (List.finRange n).foldl (fun a j ↦
    let b := wickEightJucysPackedRead prior (wickEightPackedSwapPositions code (7 - n) (8 - n + j.val))
    (a.1 + b.1, a.2 + b.2)) (6 * v.1, 36 * v.2)

/-- The `n` largest input positions of an eight-label spin. -/
def wickEightJucysSuffix (n : ℕ) (hn : n ≤ 8) : Fin n ↪ Fin 8 :=
  ⟨fun i ↦ ⟨8 - n + i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have hval := congrArg Fin.val h
    simp only at hval
    omega)⟩

private theorem foldl_add_pair {I : Type*} (L : List I) (f : I → ℕ × ℕ) (a : ℕ × ℕ) :
    L.foldl (fun b i ↦ (b.1 + (f i).1, b.2 + (f i).2)) a =
      (a.1 + (L.map fun i ↦ (f i).1).sum, a.2 + (L.map fun i ↦ (f i).2).sum) := by
  induction L generalizing a with
  | nil => simp
  | cons i tail ih => simp [ih, Nat.add_assoc]

/-- The packed factor calculation reads exactly the mathematical neighboring spins. -/
theorem wickEightJucysPackedStage_code (prior : WickJucysPackedPairTable) (n : ℕ) (hn : n ≤ 7)
    (s : WickEightSpin) :
    let labels := wickEightJucysSuffix (n + 1) (by omega)
    let v := fun t : WickEightSpin ↦ wickEightJucysPackedRead prior (wickEightPermCode t)
    wickEightJucysPackedStage prior n (wickEightPermCode s) =
      (6 * (v s).1 + ∑ j : Fin n, (v (s * Equiv.swap (labels 0) (labels j.succ))).1,
       36 * (v s).2 + ∑ j : Fin n, (v (s * Equiv.swap (labels 0) (labels j.succ))).2) := by
  intro labels v
  have hzero : (labels 0).val = 7 - n := by
    change 8 - (n + 1) + 0 = 7 - n
    omega
  have hsucc (j : Fin n) : (labels j.succ).val = 8 - n + j.val := by
    change 8 - (n + 1) + (j.val + 1) = 8 - n + j.val
    omega
  have hswap (j : Fin n) :
      wickEightPackedSwapPositions (wickEightPermCode s) (7 - n) (8 - n + j.val) =
        wickEightPermCode (s * Equiv.swap (labels 0) (labels j.succ)) := by
    rw [← hzero, ← hsucc j, wickEightPackedSwapPositions_code]
  unfold wickEightJucysPackedStage
  rw [foldl_add_pair]
  simp only [← List.ofFn_eq_map, List.sum_ofFn, hswap, v]

/-- Check the next table entry in both channels against the packed local recurrence. -/
def wickEightJucysPackedTransitionCheck (prior next : WickJucysPackedPairTable)
    (n code : ℕ) : Bool :=
  wickEightJucysPackedRead next code == wickEightJucysPackedStage prior n code

/-- A checked entry of the next stage has the exact mathematical value in both channels. -/
theorem wickEightJucysPackedTransition_correct (prior next : WickJucysPackedPairTable)
    (n : ℕ) (hn : 0 < n) (hfit : n ≤ 7) (w₁ w₂ : WickEightSpin → ℕ) (s : WickEightSpin)
    (hprior : ∀ t : WickEightSpin, wickEightJucysPackedRead prior (wickEightPermCode t) =
      (wickJucysConvolution (wickEightJucysSuffix n (by omega)) 6 w₁ t,
        wickJucysConvolution (wickEightJucysSuffix n (by omega)) 36 w₂ t))
    (hcheck : wickEightJucysPackedTransitionCheck prior next n (wickEightPermCode s) = true) :
    wickEightJucysPackedRead next (wickEightPermCode s) =
      (wickJucysConvolution (wickEightJucysSuffix (n + 1) (by omega)) 6 w₁ s,
        wickJucysConvolution (wickEightJucysSuffix (n + 1) (by omega)) 36 w₂ s) := by
  let labels := wickEightJucysSuffix (n + 1) (by omega)
  let rest := wickEightJucysSuffix n (by omega)
  have he : (Fin.succEmb n).trans labels = rest := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    change 8 - (n + 1) + (j.val + 1) = 8 - n + j.val
    omega
  have hh : wickEightJucysPackedRead next (wickEightPermCode s) =
      wickEightJucysPackedStage prior n (wickEightPermCode s) := beq_iff_eq.mp hcheck
  rw [hh, wickEightJucysPackedStage_code prior n hfit, wickJucysConvolution_succ hn labels 6 w₁ s,
    wickJucysConvolution_succ hn labels 36 w₂ s]
  simp only [hprior, he, labels, rest]

example : wickEightPackedSwapPositions 342391 0 1 = 2177399 := by decide +kernel

end PEPSProofs.ReadoutBorn
