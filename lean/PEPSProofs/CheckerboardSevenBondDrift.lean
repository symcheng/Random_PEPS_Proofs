import PEPSProofs.CheckerboardSevenBondWindowCosts

/-! Both axial translation differences cancel with the phase flipped. Only
the identity and anti-diagonal reflection enter the strip average. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open TNLean.PEPS (TorusVertex torusGraph IncidentEdge)
open scoped Classical ENNReal
set_option maxRecDepth 4096

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L
local notation "W" => ReadoutEightWindow
local notation "atSite" => readoutEightTorusWindowVertex
local notation "word" => readoutEightTorusWord
local notation "halo" => checkerboardSevenFaceHalo (L := L)
open CheckerboardNine (oriented cornerOffset)

abbrev PotentialTable := Bool → (Fin 6 → Fin 3) → ℤ

def changeStrip (P : PotentialTable) (c : Bool) (w : W) :=
  P (!c) (readoutEightWindowRightStrip w) - P c (readoutEightWindowLeftStrip w)

/-- Read a transposed two-column strip as two consecutive rows. -/
def rowTable (P : PotentialTable) : PotentialTable :=
  fun c v ↦ P c (v ∘ ![0,2,4,1,3,5])

def driftAt (P Q : PotentialTable) (c : Bool) (w : W) : ℝ :=
  ((changeStrip P c (w ∘ readoutEightWindowSymmetry 2) : ℝ) +
   (changeStrip P c (w ∘ readoutEightWindowSymmetry 6) : ℝ) +
   (changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 5) : ℝ) +
   (changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 1) : ℝ)) / 20000000

omit [Fact (2 < L)] in
theorem shift_opposite (he : 2 ∣ L) (phase : ZMod 2) (i : Fin 8) (x : TV) :
    whiteSite he phase (x + readoutEightTorusOffset (CheckerboardNine.stripShift i)) =
      !(whiteSite he phase x) := by
  apply whiteSite_adj he phase
  fin_cases i <;> simp [CheckerboardNine.stripShift, readoutEightWindowPosition,
    readoutEightWindowSymmetry, readoutEightTorusOffset, TNLean.PEPS.torusGraph_adj,
    TNLean.PEPS.torusHorizontalNeighbor, TNLean.PEPS.torusVerticalNeighbor, add_assoc]

omit [Fact (2 < L)] in
theorem strip_cancels (P : PotentialTable) (he : 2 ∣ L) (phase : ZMod 2)
    (S : Finset TV) (i : Fin 8) :
    (∑ x, (changeStrip P (whiteSite he phase x) (CheckerboardNine.oriented S i x) : ℝ)) = 0 := by
  have h := shift_opposite he phase i
  rw [← Int.cast_sum, Int.cast_eq_zero]
  simp only [changeStrip, CheckerboardNine.strip_shift, ← h, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact Equiv.sum_comp
    (Equiv.addRight (readoutEightTorusOffset (L := L) (CheckerboardNine.stripShift i)))
    (fun x ↦ P (whiteSite he phase x) (readoutEightWindowLeftStrip (CheckerboardNine.oriented S i x)))

omit [Fact (2 < L)] in
theorem drift_cancels (P Q : PotentialTable) (he : 2 ∣ L) (phase : ZMod 2)
    (S : Finset TV) :
    (∑ x, driftAt P Q (whiteSite he phase x) (word S x)) = 0 := by
  simp only [driftAt, ← Finset.sum_div, Finset.sum_add_distrib]
  have h (R : PotentialTable) (i : Fin 8) :
      (∑ x, (changeStrip R (whiteSite he phase x)
        (word S x ∘ readoutEightWindowSymmetry i) : ℝ)) = 0 :=
    strip_cancels R he phase S i
  rw [h, h, h, h]
  norm_num

theorem stencil_indices :
    ∀ i : Fin 6,
      let left : Fin 6 → Fin 9 := ![0,1,3,4,6,7]
      let right : Fin 6 → Fin 9 := ![1,2,4,5,7,8]
      let r : Fin 6 → Fin 6 := ![0,2,4,1,3,5]
      let top : Fin 6 → Fin 9 := ![0,1,2,3,4,5]
      let bottom : Fin 6 → Fin 9 := ![3,4,5,6,7,8]
      let s := readoutEightWindowSymmetry
      s 5 (left (r i)) = s 2 (top i) ∧ s 5 (right (r i)) = s 2 (bottom i) ∧
      s 1 (left (r i)) = s 6 (top i) ∧ s 1 (right (r i)) = s 6 (bottom i) := by
  decide

def rowChange (Q : PotentialTable) (c : Bool) (w : W) :=
  Q (!c) (fun i ↦ w (![3,4,5,6,7,8] i)) - Q c (fun i ↦ w (![0,1,2,3,4,5] i))

theorem drift_eq (P Q : PotentialTable) (c : Bool) (w : W) :
    let a := w ∘ readoutEightWindowSymmetry 2
    let b := w ∘ readoutEightWindowSymmetry 6
    driftAt P Q c w = ((changeStrip P c a : ℝ) + changeStrip P c b +
      rowChange Q c a + rowChange Q c b) / 20000000 := by
  have ha : changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 5) =
      rowChange Q c (w ∘ readoutEightWindowSymmetry 2) := by
    unfold changeStrip rowTable rowChange
    exact congrArg₂ (· - ·) (congrArg (Q (!c)) (funext fun i ↦ congrArg w (stencil_indices i).2.1))
      (congrArg (Q c) (funext fun i ↦ congrArg w (stencil_indices i).1))
  have hb : changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 1) =
      rowChange Q c (w ∘ readoutEightWindowSymmetry 6) := by
    unfold changeStrip rowTable rowChange
    exact congrArg₂ (· - ·) (congrArg (Q (!c)) (funext fun i ↦ congrArg w (stencil_indices i).2.2.2))
      (congrArg (Q c) (funext fun i ↦ congrArg w (stencil_indices i).2.2.1))
  dsimp only
  rw [driftAt, ha, hb]

theorem drift_blank (P Q : PotentialTable)
    (hp : ∀ c, P c (fun _ ↦ 2) = 0) (hq : ∀ c, Q c (fun _ ↦ 2) = 0) (c : Bool) :
    driftAt P Q c (fun _ ↦ 2) = 0 := by
  have h (i : Fin 8) :
      changeStrip P c ((fun _ ↦ 2) ∘ readoutEightWindowSymmetry i) = 0 := by
    change P (!c) (fun _ ↦ 2) - P c (fun _ ↦ 2) = 0
    rw [hp, hp, sub_zero]
  rw [drift_eq]
  simp [h, rowChange, hq]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
