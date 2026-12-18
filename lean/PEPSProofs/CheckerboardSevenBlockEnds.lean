import PEPSProofs.CheckerboardSevenBondPacked
import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Certify encoded endpoints against restriction of the original permutations. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

/-- Three length bits followed by sixteen blocks of three length bits and
twenty-four permutation bits. Left endpoints store the inverse permutation. -/
def unpackEnd (c : ℕ) : PackedEnd :=
  ⟨c % 8, Vector.ofFn fun i ↦
    ((c >>> (3 + 27 * i.val)) % 8, (c >>> (6 + 27 * i.val)) % 16777216)⟩

/-- Check each block against the corresponding restriction of the original spin. -/
def packedEndCheck (left : Bool) (raw c : ℕ) : Bool :=
  c % 8 == wickEightPackedLengthLookup raw &&
    (List.finRange 16).all fun i ↦
      let z := packedRestrict (maskAt i) raw
      ((c >>> (3 + 27 * i.val)) % 8, (c >>> (6 + 27 * i.val)) % 16777216) ==
        (wickEightPackedLengthLookup z, if left then wickEightPackedInverse z else z)

theorem packedEndCheck_sound {left : Bool} {raw c : ℕ}
    (h : packedEndCheck left raw c = true) : unpackEnd c = packEnd left raw := by
  obtain ⟨hlen, hslots⟩ := Bool.and_eq_true_iff.mp h
  unfold unpackEnd packEnd
  refine congrArg₂ PackedEnd.mk (beq_iff_eq.mp hlen) (congrArg Vector.ofFn ?_)
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp hslots i (List.mem_finRange i))

/-- Read just the two blocks needed for the numerator, without building vectors. -/
def fastFreeAt (l r i : ℕ) : ℕ :=
  7 ^ (14 + (l >>> (3 + 27 * i)) % 8 + (r >>> (3 + 27 * i)) % 8 -
    (l % 8 + r % 8 + wickEightPackedDistanceLookupFromInverse
      ((l >>> (6 + 27 * i)) % 16777216) ((r >>> (6 + 27 * i)) % 16777216)))

theorem fastFreeAt_eq (l r : ℕ) (i : Fin 16) :
    fastFreeAt l r i.val = freeAt (unpackEnd l) (unpackEnd r) i := by
  simp only [fastFreeAt, freeAt, unpackEnd, Vector.getElem_ofFn]

/-- Check the right endpoints in order, rejecting either unmatched tail. -/
def checkedEnds (ws cs : List ℕ) : Bool :=
  match ws, cs with
  | [], [] => true
  | w :: ws, c :: cs => packedEndCheck false w c && checkedEnds ws cs
  | _, _ => false

theorem checkedEnds_sound {ws cs : List ℕ} (h : checkedEnds ws cs = true) :
    cs.map unpackEnd = ws.map (packEnd false) := by
  induction ws generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => cases h
  | cons w ws ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
      exact congrArg₂ List.cons (packedEndCheck_sound hhead) (ih htail)

/-- Validate successive prefixes with separate kernel reductions. -/
theorem checkedEnds_split {ws cs : List ℕ} (n : ℕ)
    (h : checkedEnds (ws.take n) (cs.take n) = true)
    (t : (cs.drop n).map unpackEnd = (ws.drop n).map (packEnd false)) :
    cs.map unpackEnd = ws.map (packEnd false) := by
  calc
    _ = ((cs.take n) ++ (cs.drop n)).map unpackEnd := by rw [List.take_append_drop]
    _ = _ := by
      rw [List.map_append, checkedEnds_sound h, t, ← List.map_append, List.take_append_drop]

#print axioms packedEndCheck_sound
#print axioms fastFreeAt_eq
#print axioms checkedEnds_sound
#print axioms checkedEnds_split

end PEPSProofs.ReadoutBorn.CheckerboardSeven
