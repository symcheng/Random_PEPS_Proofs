import PEPSProofs.CheckerboardSevenBlockEnds
import PEPSProofs.CheckerboardSevenBlockLookup
import PEPSProofs.CheckerboardSevenBlockSectors
import PEPSProofs.CheckerboardSevenBondSpinBatch

/-! Kernel-checked block reductions for the two D = 7 spin moments.
The encoded endpoints and the partial sums are candidates, checked separately. -/

noncomputable section
namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

local notation "OI" => WickEightSixOrbitIndex

theorem slotNumerator_eq (l r : ℕ) (i : Fin 16) :
    slotNumerator l r i.val = freeAt (unpackEnd l) (unpackEnd r) i := by
  rw [← fastFreeAt_eq]
  simp only [slotNumerator, fastCayley_eq]
  rfl

theorem blockKernel_eq (l r : ℕ) :
    blockKernel l r = packedKernel (unpackEnd l) (unpackEnd r) := by
  simp only [blockKernel, fastSectorTotal_eq, slotNumerator_eq, packedKernel]

theorem blockMoments_eq (l : ℕ) (cs : List ℕ) :
    blockMoments l cs = ((cs.map unpackEnd).map (packedMoment (unpackEnd l))).sum := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
    have pair (k a b : ℕ) : (Nat.add k a, Nat.add (Nat.pow k 2) b) = (k, k ^ 2) + (a, b) := by
      rw [Prod.mk_add_mk]
      rfl
    rw [blockMoments, firstSum, squareSum, pair, blockKernel_eq]
    rfl

/-- Individual kernel reductions may be joined only for the original ordered list. -/
theorem blockTotals_eq {l : ℕ} {blocks : List (List ℕ)} {totals : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun cs v ↦ blockMoments l cs = v) blocks totals) :
    ((blocks.flatten.map unpackEnd).map (packedMoment (unpackEnd l))).sum = totals.sum := by
  induction h with
  | nil => rfl
  | cons eq _ ih =>
    rw [List.flatten_cons, List.map_append, List.map_append, List.sum_append, ← blockMoments_eq,
      eq, ih, List.sum_cons]

/-- Recover exactly the original pair test from checked endpoints and ordered blocks. -/
theorem pairCheck_of_blocks {M : OI → OI → ℕ × ℕ} {a b : Fin 148} {l : ℕ}
    {blocks : List (List ℕ)} {totals : List (ℕ × ℕ)}
    (hl : unpackEnd l = packEnd true (wickEightPermCode (wickEightSixRepresentative a)))
    (hr : blocks.flatten.map unpackEnd =
      (wickEightSixCachedOrbit b).map (packEnd false))
    (h : List.Forall₂ (fun cs v ↦ blockMoments l cs = v) blocks totals)
    (hs : M a b = totals.sum) : pairCheck M a b = true := by
  have hsum := blockTotals_eq h
  rw [hl, hr, List.map_map] at hsum
  have eq : M a b = packedMoments a (wickEightSixCachedOrbit b) := hs.trans hsum.symm
  unfold pairCheck
  split
  · exact beq_iff_eq.mpr eq
  · rfl

#print axioms pairCheck_of_blocks

end PEPSProofs.ReadoutBorn.CheckerboardSeven
