import PEPSProofs.CheckerboardNineWindowData
import PEPSProofs.ReadoutDeletionEightShapeTorusWord

/-! The strip term in the D = 9 certificate cancels in each orientation on a torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex)

def stripShift (i : Fin 8) : ℤ × ℤ :=
  readoutEightWindowPosition (readoutEightWindowSymmetry i 5)

theorem strip_offsets (i : Fin 8) (j : Fin 6) :
    readoutEightWindowPosition (readoutEightWindowSymmetry i (![1,2,4,5,7,8] j)) =
      stripShift i + readoutEightWindowPosition (readoutEightWindowSymmetry i (![0,1,3,4,6,7] j)) := by
  revert i j
  decide

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L

def oriented (S : Finset TV) (i : Fin 8) (x : TV) : ReadoutEightWindow :=
  readoutEightTorusWord S x ∘ readoutEightWindowSymmetry i

theorem strip_shift (S : Finset TV) (i : Fin 8) (x : TV) :
    readoutEightWindowRightStrip (oriented S i x) =
      readoutEightWindowLeftStrip (oriented S i (x + readoutEightTorusOffset (stripShift i))) := by
  funext j
  simp only [readoutEightWindowRightStrip, readoutEightWindowLeftStrip, oriented, Function.comp_apply,
    readoutEightTorusWord, readoutEightTorusWindowVertex, strip_offsets, add_assoc]
  congr 2
  ext <;> simp [readoutEightTorusOffset]

theorem strip_balance (S : Finset TV) (i : Fin 8) (f : (Fin 6 → Fin 3) → ℤ) :
    (∑ x, f (readoutEightWindowRightStrip (oriented S i x))) =
      ∑ x, f (readoutEightWindowLeftStrip (oriented S i x)) := by
  simp only [strip_shift]
  exact Equiv.sum_comp (Equiv.addRight (readoutEightTorusOffset (L := L) (stripShift i)))
    (fun x ↦ f (readoutEightWindowLeftStrip (oriented S i x)))

theorem translate_sum (S : Finset TV) (i : Fin 8) :
    (∑ x, translate (oriented S i x)) =
      8 * (205355 * ∑ x, readoutEightWindowTurn (oriented S i x)) +
        4 * 3003 * ∑ x, readoutEightWindowOutsideEdges (oriented S i x) := by
  have h := strip_balance S i (fun t ↦ potential (readoutEightWordValue t))
  simp only [translate, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, sub_add_cancel]

theorem correction_eq (S : Finset TV) (x : TV) :
    correction (readoutEightTorusWord S x) =
      1000 * (64 * (-4 * 205355 * readoutEightWindowHoleFour (readoutEightTorusWord S x) -
        3003 * (2 * readoutEightWindowOuter (readoutEightTorusWord S x) -
          readoutEightWindowBoundary (readoutEightTorusWord S x))) +
        ∑ i : Fin 8, translate (oriented S i x)) := by
  unfold correction
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem correction_sum (S : Finset TV) :
    (∑ x, correction (readoutEightTorusWord S x)) =
      1000 * (64 * (-4 * 205355 * (∑ x, readoutEightWindowHoleFour (readoutEightTorusWord S x)) -
        3003 * (2 * (∑ x, readoutEightWindowOuter (readoutEightTorusWord S x)) -
          ∑ x, readoutEightWindowBoundary (readoutEightTorusWord S x))) +
        ∑ i : Fin 8, (8 * (205355 * ∑ x, readoutEightWindowTurn (oriented S i x)) +
          4 * 3003 * ∑ x, readoutEightWindowOutsideEdges (oriented S i x))) := by
  simp only [correction_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [translate_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

end PEPSProofs.ReadoutBorn.CheckerboardNine
