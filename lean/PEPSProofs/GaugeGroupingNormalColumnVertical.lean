import PEPSProofs.GaugeGroupingNormalColumn

/-! The unique vertical labels of a long reference column. -/

open Matrix
open scoped Matrix

namespace PEPSProofs.GaugeGrouping

/-- Index the vertical bond at inward depth `t` from either exterior side. -/
def longColumnInwardBond (s : ℕ) (far : Bool) (t : Fin (2*s+1)) : Fin ((4*s+7)+1) :=
  ⟨if far then 4*s+7-t.val else t.val, by
    have ht := t.isLt
    cases far
    · change t.val < 4*s+7+1
      omega
    · change 4*s+7-t.val < 4*s+7+1
      omega⟩

/-- Inward depth zero and the terminal depth describe the two ends of a side's relay. -/
theorem longColumnInwardBond_zero (s : ℕ) (far : Bool) :
    longColumnInwardBond s far 0 = if far then Fin.last (4*s+7) else 0 := by
  cases far <;> rfl

/-- The column row at a given depth reads the consecutive vertical labels of its relay.
On the far side the incoming bond is north of that row. -/
theorem longColumnInwardBond_row (s : ℕ) (far : Bool) (t : Fin (2*s)) :
    let y := boundaryWireAxisSite (show 2*s ≤ 4*s+7 by omega) far t
    (if far then y.succ else y.castSucc) = longColumnInwardBond s far t.castSucc ∧
      (if far then y.castSucc else y.succ) = longColumnInwardBond s far t.succ := by
  dsimp only
  cases far
  · exact ⟨rfl,rfl⟩
  · have ht := t.isLt
    constructor
    · apply Fin.ext
      change 4*s+7-1-t.val+1 = 4*s+7-t.val
      omega
    · apply Fin.ext
      change 4*s+7-1-t.val = 4*s+7-(t.val+1)
      omega

/-- The unique expected vertical assignment: a relay from each exterior label,
with zero residual labels in the middle seven rows. -/
def longColumnVerticalExpected {p d : ℕ} [NeZero d] (_hp : 2 ≤ p)
    (x : ℕ) (bottom top : Fin d) (i : Fin ((4*Nat.clog p d+7)+1)) : Fin d :=
  let s := Nat.clog p d
  if h : i.val ≤ 2*s then
    digitRelayAssignment (p := p) (boundaryWireOffset (4*s+7) false x 0) bottom ⟨i.val, by omega⟩
  else if h : 4*s+7-i.val ≤ 2*s then
    digitRelayAssignment (p := p) (boundaryWireOffset (4*s+7) true x 0) top ⟨4*s+7-i.val, by omega⟩
  else 0

theorem longColumnVerticalExpected_inward {p d : ℕ} [NeZero d] (hp : 2 ≤ p)
    (x : ℕ) (bottom top : Fin d) (far : Bool) (t : Fin (2*Nat.clog p d+1)) :
    longColumnVerticalExpected hp x bottom top (longColumnInwardBond (Nat.clog p d) far t) =
      digitRelayAssignment (p := p) (boundaryWireOffset (4*Nat.clog p d+7) far x 0)
        (if far then top else bottom) t := by
  let s := Nat.clog p d
  have ht : t.val ≤ 2*s := by have := t.isLt; omega
  unfold longColumnVerticalExpected
  cases far
  · rw [dite_eq_left (show (longColumnInwardBond s false t).val ≤ 2*s from ht)]
    rfl
  · have ha : ¬ (longColumnInwardBond s true t).val ≤ 2*s := by
      change ¬ 4*s+7-t.val ≤ 2*s
      omega
    have hb : 4*s+7-(longColumnInwardBond s true t).val ≤ 2*s := by
      change 4*s+7-(4*s+7-t.val) ≤ 2*s
      omega
    rw [dite_eq_right ha, dite_eq_left hb]
    have he : 4*s+7-(longColumnInwardBond s true t).val = t.val := by
      change 4*s+7-(4*s+7-t.val) = t.val
      omega
    apply congrArg (digitRelayAssignment (p := p) (boundaryWireOffset (4*s+7) true x 0) top)
    exact Fin.ext he

theorem longColumnVerticalExpected_middle_zero {p d : ℕ} [NeZero d] (hp : 2 ≤ p)
    (x : ℕ) (bottom top : Fin d) (i : Fin ((4*Nat.clog p d+7)+1))
    (hn : 2*Nat.clog p d ≤ i.val) (hf : 2*Nat.clog p d ≤ 4*Nat.clog p d+7-i.val) :
    longColumnVerticalExpected hp x bottom top i = 0 := by
  let s := Nat.clog p d
  by_cases h0 : i.val ≤ 2*s
  · have hi : i = longColumnInwardBond s false (Fin.last (2*s)) := Fin.ext (by
      change i.val = 2*s
      omega)
    rw [hi, longColumnVerticalExpected_inward]
    exact digitRelayAssignment_last hp _ _
  by_cases h1 : 4*s+7-i.val ≤ 2*s
  · have hi : i = longColumnInwardBond s true (Fin.last (2*s)) := Fin.ext (by
      have := i.isLt
      change i.val = 4*s+7-2*s
      omega)
    rw [hi, longColumnVerticalExpected_inward]
    exact digitRelayAssignment_last hp _ _
  unfold longColumnVerticalExpected
  rw [dite_eq_right h0, dite_eq_right h1]

/-- The full vertical border-inclusive assignment supplied by the column matrix.
Its bottom and top entries are fixed independently of its interior bonds. -/
def longColumnVerticalLabels {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X) :
    Fin ((k+1)+1) → X :=
  Fin.cases bottom (Fin.lastCases top V)

@[simp] theorem longColumnVerticalLabels_bottom {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X) :
    longColumnVerticalLabels bottom top V 0 = bottom := rfl

@[simp] theorem longColumnVerticalLabels_top {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X) :
    longColumnVerticalLabels bottom top V (Fin.last (k+1)) = top := by
  change Fin.lastCases top V (Fin.last k) = top
  simp

@[simp] theorem longColumnVerticalLabels_internal {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X)
    (j : Fin k) : longColumnVerticalLabels bottom top V j.castSucc.succ = V j := by
  change Fin.lastCases top V j.castSucc = V j
  simp

theorem longColumnVerticalLabels_south {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X)
    (j : Fin (k+1)) : longColumnVerticalLabels bottom top V j.castSucc = Fin.cases bottom V j := by
  refine Fin.cases ?_ (fun t ↦ ?_) j
  · rfl
  · change longColumnVerticalLabels bottom top V t.castSucc.succ = V t
    exact longColumnVerticalLabels_internal bottom top V t

theorem longColumnVerticalLabels_north {X : Type*} {k : ℕ} (bottom top : X) (V : Fin k → X)
    (j : Fin (k+1)) : longColumnVerticalLabels bottom top V j.succ = Fin.lastCases top V j := rfl

end PEPSProofs.GaugeGrouping
