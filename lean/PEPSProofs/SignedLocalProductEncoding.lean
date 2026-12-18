import PEPSProofs.SignedLocalProductRectangle

/-! Boundary readout and an explicit internal assignment for the reference
tube of `app:separatortubes`. Coordinates start at zero. -/

namespace PEPSProofs.SignedLocalProduct

noncomputable section

variable {r : ℕ}

/-- The output at a site of the reference rectangle. The four horizontal
corner bits reappear one step inwards on each axis. -/
def referenceOutput (b : TubeBoundaryBond r → Fin 2) (s : Fin 2) (p : TubePos r) : Fin 2 :=
  if p.2.val = 0 then b (.inr (p.1, false))
  else if p.2.val = 4 then b (.inr (p.1, true))
  else if p.1.val = 0 then b (.inl (false, p.2))
  else if p.1.val = 2 * r + 5 then b (.inl (true, p.2))
  else if (p.1.val = 1 ∨ p.1.val = 2 * r + 4) ∧ p.2.val = 1 then
    b (.inl (decide (p.1.val ≠ 1), 0))
  else if (p.1.val = 1 ∨ p.1.val = 2 * r + 4) ∧ p.2.val = 3 then
    b (.inl (decide (p.1.val ≠ 1), 4))
  else if (p.1.val = 2 ∨ p.1.val = 2 * r + 3) ∧ p.2.val = 2 then s
  else 0

/-- The physical output reserved for a given boundary leg. -/
def boundaryOutput : TubeBoundaryBond r → TubePos r
  | .inl (right, y) =>
    let outer : Fin (2 * r + 6) := if right then Fin.last _ else 0
    let inner : Fin (2 * r + 6) := if right then ⟨2 * r + 4, by omega⟩ else ⟨1, by omega⟩
    if y.val = 0 then (inner, 1)
    else if y.val = 4 then (inner, 3)
    else (outer, y)
  | .inr (x, top) => (x, if top then 4 else 0)

theorem referenceOutput_boundary (b : TubeBoundaryBond r → Fin 2) (s : Fin 2)
    (k : TubeBoundaryBond r) : referenceOutput b s (boundaryOutput k) = b k := by
  rcases k with ⟨right, y⟩ | ⟨x, top⟩
  · cases right <;> fin_cases y <;> simp [referenceOutput, boundaryOutput]
  · cases top <;> simp [referenceOutput, boundaryOutput]

theorem referenceOutput_left (b : TubeBoundaryBond r → Fin 2) (s : Fin 2) :
    referenceOutput b s (⟨2, by omega⟩, 2) = s := by
  simp [referenceOutput]

/-- The physical string remembers every boundary bit and the common
wire bit. Reading just the left endpoint already recovers the wire bit. -/
def tubeEncode (r : ℕ) : ((TubeBoundaryBond r → Fin 2) × Fin 2) ↪ (TubePos r → Fin 2) where
  toFun x := referenceOutput x.1 x.2
  inj' := by
    rintro ⟨b, s⟩ ⟨c, t⟩ h
    change referenceOutput b s = referenceOutput c t at h
    apply Prod.ext
    · funext k
      simpa only [referenceOutput_boundary] using congrFun h (boundaryOutput k)
    · simpa only [referenceOutput_left] using congrFun h (⟨2, by omega⟩, 2)

/-- Both edges of a corner turn carry the original side bit. The only
other unpinned internal edges join the endpoints along the middle row. -/
def referenceInside (b : TubeBoundaryBond r → Fin 2) (s : Fin 2) : TubeInsideBond r → Fin 2
  | .inl (x, y) =>
    if (x.val = 0 ∨ x.val = 2 * r + 4) ∧ (y.val = 0 ∨ y.val = 4) then
      b (.inl (decide (x.val ≠ 0), y))
    else if 2 ≤ x.val ∧ x.val < 2 * r + 3 ∧ y.val = 2 then s
    else 0
  | .inr (x, y) =>
    if (x.val = 1 ∨ x.val = 2 * r + 4) ∧ y.val = 0 then
      b (.inl (decide (x.val ≠ 1), 0))
    else if (x.val = 1 ∨ x.val = 2 * r + 4) ∧ y.val = 3 then
      b (.inl (decide (x.val ≠ 1), 4))
    else 0

theorem tubeEncode_apply (b : TubeInput r) (s : Fin 2) :
    tubeEncode r (b, s) = referenceOutput b s := by
  rfl

set_option maxHeartbeats 800000 in
theorem referenceEntry_encoded_cap (b : TubeInput r) (s : Fin 2) (a c : Bool)
    (x : Fin (2 * r + 6)) (y : Fin 5)
    (h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 * r + 4 ∨ x.val = 2 * r + 5) :
    referenceEntry r x y a c
      (tubeIndex (x, y) (tubeEncode r (b, s)) b (referenceInside b s)) = 1 := by
  obtain ⟨x, hx⟩ := x
  change x = 0 ∨ x = 1 ∨ x = 2 * r + 4 ∨ x = 2 * r + 5 at h
  rcases h with rfl | rfl | rfl | rfl <;> fin_cases y <;>
    simp +arith [referenceEntry, tubeEncode_apply, referenceOutput, tubeIndex, tubeLeg,
      referenceInside, routedIndex]

set_option maxHeartbeats 600000 in
/-- Each site contributes one on the canonical assignment, except for
the weights at the two ends of the wire. -/
theorem referenceEntry_encoded (b : TubeInput r) (s : Fin 2) (a c : Bool) (p : TubePos r) :
    referenceEntry r p.1 p.2 a c
        (tubeIndex p (tubeEncode r (b, s)) b (referenceInside b s)) =
      if (p.1.val, p.2.val) = (2, 2) then template true a (wireIndex true s)
      else if (p.1.val, p.2.val) = (2 * r + 6 - 3, 2) then template false c (wireIndex false s)
      else 1 := by
  obtain ⟨x, y⟩ := p
  by_cases h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 * r + 4 ∨ x.val = 2 * r + 5
  · rw [referenceEntry_encoded_cap b s a c x y h]
    simp [show x.val ≠ 2 by omega, show x.val ≠ 2 * r + 3 by omega]
  obtain ⟨x, hx⟩ := x
  simp only at h
  have h' : (x = 2 ∨ x = 2 * r + 3) ∨ 2 < x ∧ x < 2 * r + 3 := by omega
  rcases h' with he | ⟨hl, hr⟩
  · rcases he with rfl | rfl <;> fin_cases y <;>
      simp +arith [referenceEntry, tubeEncode_apply, referenceOutput, tubeIndex, tubeLeg,
        referenceInside, routedIndex, wireIndex]
  · fin_cases y <;> simp [referenceEntry, tubeEncode_apply, referenceOutput,
      tubeIndex, tubeLeg, referenceInside, routedIndex, hl, hr, hl.ne', hr.ne,
      show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 * r + 4 by omega,
      show x ≠ 2 * r + 5 by omega, show x < 2 * r + 5 by omega,
      show x - 1 ≠ 0 by omega, show x - 1 ≠ 2 * r + 4 by omega,
      show 2 ≤ x - 1 by omega, show x - 1 < 2 * r + 3 by omega, hl.le]

end

end PEPSProofs.SignedLocalProduct
