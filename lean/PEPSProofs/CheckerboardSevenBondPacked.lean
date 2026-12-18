import PEPSProofs.CheckerboardSevenBondRestriction

/-! Packed restriction and exact free numerators. Reuse the certified Cayley length lookup. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "len" => wickSpinLength
local notation "dist₈" => wickSpinDistance
local notation "enc" => wickEightPermCode
local notation "dig" => wickEightPackedDigit

attribute [local irreducible] wickEightPermCode wickEightPackedDigit
  wickEightPackedLengthLookup wickEightPackedDistanceLookupFromInverse wickEightPack

def packedDelete (j : Fin 8) (w : ℕ) : ℕ :=
  let next := dig w j.val
  wickEightPack fun k ↦
    let v := dig w k
    if v = j.val then next else if v = next then j.val else v

theorem packedDelete_eq (j : Fin 8) (x : WickEightSpin) :
    packedDelete j (enc x) = enc (deleteSlot j x) := by
  unfold packedDelete
  refine wickEightPack_eq _ _ ?_
  intro k
  simp only [wickEightPackedDigit_code, Fin.val_inj, deleteSlot, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]
  split_ifs <;> rfl

def packedRestrict (P : Pattern) (w : ℕ) : ℕ :=
  (inactiveSlots P).foldr packedDelete w

theorem packedRestrict_eq (P : Pattern) (x : WickEightSpin) :
    packedRestrict P (enc x) = enc (restrictSpin P x) := by
  unfold packedRestrict restrictSpin
  induction inactiveSlots P with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons, List.foldr_cons, ih, packedDelete_eq]

def maskAt (i : Fin 16) : Pattern := Finset.univ.filter fun j ↦ i.val.testBit j.val

theorem maskAt_bijective : Function.Bijective maskAt := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact show ∀ i j, maskAt i = maskAt j → i = j by decide +kernel
  rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
  rfl

structure PackedEnd where
  length : ℕ
  slots : Vector (ℕ × ℕ) 16

def packEnd (left : Bool) (w : ℕ) : PackedEnd :=
  ⟨wickEightPackedLengthLookup w, Vector.ofFn fun i ↦
    let z := packedRestrict (maskAt i) w
    (wickEightPackedLengthLookup z, if left then wickEightPackedInverse z else z)⟩

def freeAt (x y : PackedEnd) (i : Fin 16) : ℕ :=
  let u := x.slots[i.val]
  let v := y.slots[i.val]
  7 ^ (14 + u.1 + v.1 - (x.length + y.length + wickEightPackedDistanceLookupFromInverse u.2 v.2))

theorem freeAt_eq (x y : WickEightSpin) (i : Fin 16) :
    freeAt (packEnd true (enc x)) (packEnd false (enc y)) i = freeNumerator x y (maskAt i) := by
  rw [freeNumerator_restrict]
  simp only [freeAt, packEnd, Vector.getElem_ofFn, Fin.eta, ite_true, Bool.false_eq_true, ite_false,
    packedRestrict_eq, wickEightPackedInverse_code, wickEightPackedLengthLookup_code,
    wickEightPackedDistanceLookupFromInverse_code]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
