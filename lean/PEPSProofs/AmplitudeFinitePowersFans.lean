import PEPSProofs.AmplitudeFinitePowersLocalCut

/-! Six routes between adjacent pairs on opposite sides of an edge. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ReadoutBorn.CheckerboardStar

/-- Three choices for the second vertex in the left half-plane. -/
def partner : Fin 3 → Point := ![(0,1),(-1,0),(0,-1)]

def reflectPoint (p : Point) : Point := (1 - p.1, p.2)

/-- Six edge-disjoint paths from a two-vertex set to six distinct rows.
A repeated final vertex pads the shorter paths. -/
def fan : Fin 3 → Fin 6 → Fin 7 → Point :=
  ![![![(0,0),(-1,0),(-1,-1),(-1,-2),(0,-2),(0,-2),(0,-2)],
      ![(0,0),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1)],
      ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
      ![(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)],
      ![(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)],
      ![(0,1),(-1,1),(-1,2),(-1,3),(0,3),(0,3),(0,3)]],
    ![![(-1,0),(-1,-1),(-1,-2),(0,-2),(0,-2),(0,-2),(0,-2)],
      ![(0,0),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1)],
      ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
      ![(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1)],
      ![(-1,0),(-2,0),(-2,1),(-2,2),(-1,2),(0,2),(0,2)],
      ![(-1,0),(-1,1),(-1,2),(-1,3),(0,3),(0,3),(0,3)]],
    ![![(0,-1),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2)],
      ![(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1)],
      ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
      ![(0,-1),(-1,-1),(-2,-1),(-2,0),(-2,1),(-1,1),(0,1)],
      ![(0,0),(-1,0),(-1,1),(-1,2),(0,2),(0,2),(0,2)],
      ![(0,0),(0,1),(0,2),(0,3),(0,3),(0,3),(0,3)]]]

theorem fan_ends : ∀ d i,
    (fan d i 0 = 0 ∨ fan d i 0 = partner d) ∧
      fan d i (Fin.last 6) = (0, (i.val : ℤ) - 2) := by
  decide +kernel

def fanTag (d : Fin 3) (p q : Point) : Fin 6 :=
  let x := min p.1 q.1
  let y := min p.2 q.2
  if x = 0 then
    if y = -2 then 0 else if y = -1 then 1 else if d = 0 then 4 else if d = 1 then 3 else 5
  else if d = 0 then
    if y ≤ 0 then 0 else 5
  else if d = 1 then
    if y < 0 then 0 else if x = -2 ∨ (y = 2 ∧ p.2 = q.2) then 4 else 5
  else
    if x = -2 ∨ y = -1 ∨ (y = 1 ∧ p.2 = q.2) then 3 else 4

theorem fan_tags : ∀ d i (j : Fin 6),
    let p := fan d i j.castSucc
    let q := fan d i j.succ
    p = q ∨ (coordinateAdjacent p q ∧ fanTag d p q = i ∧ fanTag d q p = i) := by
  unfold coordinateAdjacent
  decide +kernel

theorem fan_box : ∀ d i j, (fan d i j).1 ≤ 0 ∧
    inOffsetBox 3 (fan d i j) ∧ inOffsetBox 3 (reflectPoint (fan d i j)) := by
  unfold inOffsetBox
  decide +kernel

def sixTag (a b : Fin 3) (p q : Point) : ℤ :=
  if p.1 ≤ 0 ∧ q.1 ≤ 0 then (fanTag a p q).val - (2 : ℤ)
  else if 0 < p.1 ∧ 0 < q.1 then (fanTag b (reflectPoint p) (reflectPoint q)).val - (2 : ℤ)
  else p.2

def TaggedStep (a b : Fin 3) (i : Fin 6) (p q : Point) : Prop :=
  inOffsetBox 3 p ∧ inOffsetBox 3 q ∧ coordinateAdjacent p q ∧
    sixTag a b p q = i.val - (2 : ℤ) ∧ sixTag a b q p = i.val - (2 : ℤ)

theorem left_fan (a b : Fin 3) (i j : Fin 6) :
    let p := fan a i j.castSucc
    let q := fan a i j.succ
    p = q ∨ TaggedStep a b i p q := by
  rcases fan_tags a i j with h | ⟨hd, hs, ht⟩
  · exact Or.inl h
  obtain ⟨hp, hp', _⟩ := fan_box a i j.castSucc
  obtain ⟨hq, hq', _⟩ := fan_box a i j.succ
  exact Or.inr ⟨hp', hq', hd, by simp [sixTag, hp, hq, hs], by simp [sixTag, hp, hq, ht]⟩

theorem right_fan (a b : Fin 3) (i j : Fin 6) :
    let p := reflectPoint (fan b i j.castSucc)
    let q := reflectPoint (fan b i j.succ)
    p = q ∨ TaggedStep a b i p q := by
  rcases fan_tags b i j with h | ⟨hd, hs, ht⟩
  · exact Or.inl (congrArg reflectPoint h)
  have hi (p : Point) : reflectPoint (reflectPoint p) = p := by simp [reflectPoint]
  have hn (l : Fin 7) : 0 < (reflectPoint (fan b i l)).1 :=
    sub_pos.mpr (lt_of_le_of_lt (fan_box b i l).1 zero_lt_one)
  refine Or.inr ⟨(fan_box b i _).2.2, (fan_box b i _).2.2, ?_, ?_, ?_⟩
  · simp only [coordinateAdjacent, reflectPoint] at hd ⊢
    omega
  · simp [sixTag, hn, not_le.mpr (hn _), hi, hs]
  · simp [sixTag, hn, not_le.mpr (hn _), hi, ht]

theorem middle_fan (a b : Fin 3) (i : Fin 6) :
    TaggedStep a b i (fan a i (Fin.last 6)) (reflectPoint (fan b i (Fin.last 6))) := by
  rw [(fan_ends a i).2, (fan_ends b i).2]
  simp [TaggedStep, sixTag, reflectPoint, inOffsetBox, coordinateAdjacent, abs_le]
  omega

theorem six_change (P : Point → Prop) (a b : Fin 3)
    (h : ¬(P 0 ↔ P (starSpoke 0))) (ha : P (partner a) ↔ P 0)
    (hb : P (reflectPoint (partner b)) ↔ P (starSpoke 0)) (i : Fin 6) :
    ∃ p q, TaggedStep a b i p q ∧ ¬(P p ↔ P q) := by
  by_contra! hn
  have same (p q : Point) (hp : p = q ∨ TaggedStep a b i p q) : P p ↔ P q := by
    rcases hp with rfl | ht
    · rfl
    · exact hn p q ht
  have left (j : Fin (6 + 1)) : P (fan a i j) ↔ P 0 := by
    induction j using Fin.induction with
    | zero =>
      rcases (fan_ends a i).1 with he | he <;> rw [he]
      exact ha
    | succ j ih => exact (same _ _ (left_fan a b i j)).symm.trans ih
  have right (j : Fin (6 + 1)) : P (reflectPoint (fan b i j)) ↔ P (starSpoke 0) := by
    induction j using Fin.induction with
    | zero =>
      rcases (fan_ends b i).1 with he | he <;> rw [he]
      · rfl
      · exact hb
    | succ j ih => exact (same _ _ (right_fan a b i j)).symm.trans ih
  exact h ((left _).symm.trans ((hn _ _ (middle_fan a b i)).trans (right _)))

end PEPSProofs.AmplitudeFinitePowers
