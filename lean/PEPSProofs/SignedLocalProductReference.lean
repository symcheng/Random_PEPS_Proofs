import PEPSProofs.SignedLocalProductTemplate

/-! The reference sites from `app:separatortubes`, with zero-based coordinates.
In `torusBondNetwork_one` the top leg of (x,y) meets the bottom leg of
(x,y+1). Thus row 0 is the bottom of the tube and row 4 is the top. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

/-- Reconstruct the allowed five indices from the incoming bits at a
nonendpoint site. A fixed point imposes every route delta and pins every
unused leg, including an unused physical output, to zero. The two outer
rows carry a vertical boundary bit even at a horizontal turn. -/
def routedIndex (r x y : ℕ) (i : TubeIndex) : TubeIndex :=
  let (_, u, e, d, w) := i
  if y = 0 then
    if x = 0 then (d, 0, w, d, w)
    else if x = 1 then (d, w, 0, d, w)
    else if x = 2 * r + 5 then (d, 0, e, d, e)
    else if x = 2 * r + 4 then (d, e, e, d, 0)
    else (d, 0, 0, d, 0)
  else if y = 4 then
    if x = 0 then (u, u, w, 0, w)
    else if x = 1 then (u, u, 0, w, w)
    else if x = 2 * r + 5 then (u, u, e, 0, e)
    else if x = 2 * r + 4 then (u, u, e, e, 0)
    else (u, u, 0, 0, 0)
  else if x = 0 then (w, 0, 0, 0, w)
  else if x = 2 * r + 5 then (e, 0, e, 0, 0)
  else if (x = 1 ∨ x = 2 * r + 4) ∧ y = 1 then (d, 0, 0, d, 0)
  else if (x = 1 ∨ x = 2 * r + 4) ∧ y = 3 then (u, u, 0, 0, 0)
  else if 2 < x ∧ x < 2 * r + 6 - 3 ∧ y = 2 then (0, 0, w, 0, w)
  else (0, 0, 0, 0, 0)

/-- One entry of the signed reference array on the rectangle
`0 ≤ x < 2*r+6`, `0 ≤ y < 5`. Only the two endpoints carry weights. -/
def referenceEntry (r x y : ℕ) (a b : Bool) (i : TubeIndex) : ℂ :=
  if (x, y) = (2, 2) then template true a i
  else if (x, y) = (2 * r + 6 - 3, 2) then template false b i
  else if i = routedIndex r x y i then 1 else 0

theorem referenceEntry_left (r : ℕ) (a b : Bool) :
    referenceEntry r 2 2 a b = template true a := by
  funext i
  simp [referenceEntry]

theorem referenceEntry_right (r : ℕ) (a b : Bool) :
    referenceEntry r (2 * r + 6 - 3) 2 a b = template false b := by
  funext i
  simp [referenceEntry]

theorem referenceEntry_nonendpoint {r x y : ℕ} (hl : (x, y) ≠ (2, 2))
    (hr : (x, y) ≠ (2 * r + 6 - 3, 2)) (a b c d : Bool) :
    referenceEntry r x y a b = referenceEntry r x y c d := by
  funext i
  simp only [referenceEntry, ite_eq_right hl, ite_eq_right hr]

theorem norm_template_le_one (left sign : Bool) (i : TubeIndex) :
    ‖template left sign i‖ ≤ 1 := by
  unfold template
  split_ifs <;> norm_num

theorem norm_referenceEntry_le_one (r x y : ℕ) (a b : Bool) (i : TubeIndex) :
    ‖referenceEntry r x y a b i‖ ≤ 1 := by
  unfold referenceEntry
  split_ifs
  · exact norm_template_le_one _ _ _
  · exact norm_template_le_one _ _ _
  · simp
  · simp

/-- The internal wire transmits the west bit to the east and has no
other nonzero physical or vertical index. -/
theorem referenceEntry_wire {r x : ℕ} (hx : 2 < x) (hx' : x < 2 * r + 3)
    (a b : Bool) (p u e d w : Fin 2) :
    referenceEntry r x 2 a b (p, u, e, d, w) =
      if p = 0 ∧ u = 0 ∧ e = w ∧ d = 0 then 1 else 0 := by
  simp [referenceEntry, routedIndex, hx, hx', hx.ne', hx'.ne,
    show x ≠ 0 by omega, show x ≠ 2 * r + 5 by omega]

/-- Contract the two internal bonds of a three-site bend at any corner,
with the unused legs fixed to zero. The two vertical boundary bits u, v
and the side bit w are copied to the three distinct outputs p, q, s. -/
theorem referenceEntry_corner (r : ℕ) (a b right top : Bool) (p q s u v w : Fin 2) :
    let x := if right then 2 * r + 5 else 0
    let x' := if right then 2 * r + 4 else 1
    let y := if top then 4 else 0
    let y' := if top then 3 else 1
    let legs (out vo ho vi hi : Fin 2) : TubeIndex :=
      (out, if top then vo else vi, if right then ho else hi,
            if top then vi else vo, if right then hi else ho)
    (∑ j : Fin 2, ∑ k : Fin 2,
      referenceEntry r x y a b (legs p u w 0 j) *
      referenceEntry r x' y a b (legs q v j k 0) *
      referenceEntry r x' y' a b (legs s k 0 0 0)) =
        if p = u ∧ q = v ∧ s = w then 1 else 0 := by
  cases right <;> cases top <;>
    simp [referenceEntry, routedIndex, ite_and, Finset.sum_ite_irrel] <;>
    split_ifs <;> rfl

end

end PEPSProofs.SignedLocalProduct
