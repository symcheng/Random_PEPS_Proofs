import PEPSProofs.SignedLocalProductBlocks
import Mathlib.Logic.Equiv.Set

/-! The geometric cut of the selected tubes of `app:separatortubes`, used in
`thm:signedlocalproducts`. Orient bonds to the right and upwards, as in
`TNLean.PEPS.torusBondNetwork_one`. A bond is stored at its initial site. -/

namespace PEPSProofs.SignedLocalProduct

open TNLean.PEPS (TorusVertex)
noncomputable section

abbrev TorusBond (L : ℕ) := TorusVertex L L × Bool
abbrev TubePos (r : ℕ) := Fin (2 * r + 6) × Fin 5

/-- Left/right edges by row, then bottom/top edges by column.
The high end of each axis is `true`. -/
abbrev TubeBoundaryBond (r : ℕ) := (Bool × Fin 5) ⊕ (Fin (2 * r + 6) × Bool)

/-- Horizontal and vertical internal bonds, indexed by their initial sites. -/
abbrev TubeInsideBond (r : ℕ) :=
  (Fin (2 * r + 5) × Fin 5) ⊕ (Fin (2 * r + 6) × Fin 4)

abbrev TubeBond (r : ℕ) := TubeBoundaryBond r ⊕ TubeInsideBond r

variable {r L t : ℕ} (a : Fin t ↪ TubeSquare r L)

private def splitRange {X Y : Type*} (f : X → Y) (hf : Function.Injective f) :
    Y ≃ { y // y ∉ Set.range f } ⊕ X := by
  classical
  exact (Equiv.sumCompl (· ∈ Set.range f)).symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective f hf).symm))

abbrev OutsideVertex :=
  { v : TorusVertex L L // v ∉ Set.range
    (fun x : Fin t × TubePos r ↦ tubeSite x.2.1 x.2.2 (a x.1)) }

/-- Split all torus sites into the exterior and the selected tubes. -/
def tubeVertexEquiv : TorusVertex L L ≃ OutsideVertex a ⊕ (Fin t × TubePos r) := by
  refine splitRange (fun x : Fin t × TubePos r ↦ tubeSite x.2.1 x.2.2 (a x.1)) ?_
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have hpq : p = q := tubeSite_offsets h
  subst q
  exact Prod.ext (a.injective (tubeSite_injective p.1 p.2 h)) rfl

@[simp] theorem tubeVertexEquiv_symm_inr (i : Fin t) (p : TubePos r) :
    (tubeVertexEquiv a).symm (.inr (i, p)) = tubeSite p.1 p.2 (a i) := by
  rfl

@[simp] theorem tubeVertexEquiv_symm_inl (k : OutsideVertex a) :
    (tubeVertexEquiv a).symm (.inl k) = k.val := by
  rfl

/-- Shift both coordinates by one. This includes the incoming bonds on
the left and bottom even for a tube touching the periodic seam.
The last coordinate is `true` for vertical bonds. -/
private def bondOffset : TubeBond r → Fin (2 * r + 7) × Fin 6 × Bool
  | .inl (.inl (false, y)) => (0, y.succ, false)
  | .inl (.inl (true, y)) => (Fin.last _, y.succ, false)
  | .inl (.inr (x, false)) => (x.succ, 0, true)
  | .inl (.inr (x, true)) => (x.succ, Fin.last _, true)
  | .inr (.inl (x, y)) => (x.succ.castSucc, y.succ, false)
  | .inr (.inr (x, y)) => (x.succ, y.succ.castSucc, true)

private theorem bondOffset_injective : Function.Injective (bondOffset (r := r)) := by
  rintro ((⟨_ | _, y⟩ | ⟨x, _ | _⟩) | (⟨x, y⟩ | ⟨x, y⟩))
    ((⟨_ | _, v⟩ | ⟨u, _ | _⟩) | (⟨u, v⟩ | ⟨u, v⟩)) h <;>
    simp only [bondOffset, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_last, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at h ⊢ <;>
    simp_all <;> omega

/-- The initial torus site and orientation of a bond incident to this tube. -/
def tubeBondSite (s : TubeSquare r L) (b : TubeBond r) : TorusBond L :=
  (tubeSite (bondOffset b).1 (bondOffset b).2.1 s - (1, 1), (bondOffset b).2.2)

private theorem tubeBondSite_offsets {s u : TubeSquare r L} {b c : TubeBond r}
    (h : tubeBondSite s b = tubeBondSite u c) : b = c := by
  have hs : tubeSite (bondOffset b).1 (bondOffset b).2.1 s =
      tubeSite (bondOffset c).1 (bondOffset c).2.1 u :=
    sub_left_injective (Prod.mk.inj h).1
  apply bondOffset_injective
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.mk.inj h).2)
  · have hx := congrArg (fun v : TorusVertex L L ↦ v.1.val % (2 * (2 * r + 6))) hs
    simpa only [tubeSite, tube_axis_offset s.1 (x := (bondOffset b).1.val) (by omega),
      tube_axis_offset u.1 (x := (bondOffset c).1.val) (by omega)] using hx
  · have hy := congrArg (fun v : TorusVertex L L ↦ v.2.val % (2 * (2 * r + 6))) hs
    simpa only [tubeSite, tube_axis_offset s.2 (x := (bondOffset b).2.1.val) (by omega),
      tube_axis_offset u.2 (x := (bondOffset c).2.1.val) (by omega)] using hy

abbrev OutsideBond :=
  { e : TorusBond L // e ∉ Set.range
    (fun x : Fin t × TubeBond r ↦ tubeBondSite (a x.1) x.2) }

/-- No initial site and direction is used twice, even across different tubes. -/
def tubeBondEquiv : TorusBond L ≃ OutsideBond a ⊕ (Fin t × TubeBond r) := by
  refine splitRange (fun x : Fin t × TubeBond r ↦ tubeBondSite (a x.1) x.2) ?_
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hbc : b = c := tubeBondSite_offsets h
  subst c
  exact Prod.ext (a.injective (tubeSite_injective (bondOffset b).1 (bondOffset b).2.1
    (sub_left_injective (Prod.mk.inj h).1))) rfl

@[simp] theorem tubeBondEquiv_symm_inr (i : Fin t) (b : TubeBond r) :
    (tubeBondEquiv a).symm (.inr (i, b)) = tubeBondSite (a i) b := by
  rfl

@[simp] theorem tubeBondEquiv_symm_inl (k : OutsideBond a) :
    (tubeBondEquiv a).symm (.inl k) = k.val := by
  rfl

/-- The legs in TNLean's top, right, bottom, left order correspond to
`(vertical, pos)` equal to `(true,true)`, `(false,true)`, `(true,false)`,
`(false,false)`, respectively. -/
def torusLeg (v : TorusVertex L L) (vertical pos : Bool) : TorusBond L :=
  match vertical, pos with
  | true, true => (v, true)
  | false, true => (v, false)
  | true, false => ((v.1, v.2 - 1), true)
  | false, false => ((v.1 - 1, v.2), false)

/-- A leg uses its side's boundary bit at the edge and an internal bit elsewhere. -/
def tubeLeg (p : TubePos r) (vertical pos : Bool) : TubeBond r :=
  match vertical, pos with
  | true, true =>
    if h : p.2.val < 4 then .inr (.inr (p.1, ⟨p.2, h⟩)) else .inl (.inr (p.1, true))
  | false, true =>
    if h : p.1.val < 2 * r + 5 then .inr (.inl (⟨p.1, h⟩, p.2)) else .inl (.inl (true, p.2))
  | true, false =>
    if h : p.2.val = 0 then .inl (.inr (p.1, false))
    else .inr (.inr (p.1, ⟨p.2.val - 1, by omega⟩))
  | false, false =>
    if h : p.1.val = 0 then .inl (.inl (false, p.2))
    else .inr (.inl (⟨p.1.val - 1, by omega⟩, p.2))

private theorem bondOffset_leg (p : TubePos r) (vertical pos : Bool) :
    bondOffset (tubeLeg p vertical pos) =
      (if vertical || pos then p.1.succ else p.1.castSucc,
       if !vertical || pos then p.2.succ else p.2.castSucc, vertical) := by
  cases vertical <;> cases pos <;> simp only [tubeLeg] <;> split <;>
    simp only [bondOffset, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last, Fin.val_zero, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte] <;>
    simp <;> omega

/-- Reading any tube leg gives exactly the global bond at that site. -/
theorem tubeBondSite_leg (s : TubeSquare r L) (p : TubePos r) (vertical pos : Bool) :
    tubeBondSite s (tubeLeg p vertical pos) =
      torusLeg (tubeSite p.1 p.2 s) vertical pos := by
  cases vertical <;> cases pos <;>
    simp [tubeBondSite, bondOffset_leg, torusLeg, tubeSite, ← add_assoc]

theorem tubeBondEquiv_leg (i : Fin t) (p : TubePos r) (vertical pos : Bool) :
    tubeBondEquiv a (torusLeg (tubeSite p.1 p.2 (a i)) vertical pos) =
      .inr (i, tubeLeg p vertical pos) := by
  rw [← Equiv.eq_symm_apply, tubeBondEquiv_symm_inr, tubeBondSite_leg]

/-- Both ends of an internal bond lie in the tube. -/
private theorem tubeInsideBond_leg (b : TubeInsideBond r) (pos : Bool) :
    ∃ (p : TubePos r) (vertical : Bool), tubeLeg p vertical pos = .inr b := by
  rcases b with (⟨x, y⟩ | ⟨x, y⟩) <;> cases pos
  · exact ⟨(x.succ, y), false, by simp [tubeLeg]⟩
  · exact ⟨(x.castSucc, y), false, by simp [tubeLeg]⟩
  · exact ⟨(x, y.succ), true, by simp [tubeLeg]⟩
  · exact ⟨(x, y.castSucc), true, by simp [tubeLeg]⟩

private theorem torusLeg_eq {v w : TorusVertex L L} {d e pos : Bool}
    (h : torusLeg v d pos = torusLeg w e pos) : v = w := by
  cases d <;> cases e <;> cases pos <;> simp [torusLeg, Prod.ext_iff] at h ⊢ <;> exact h

/-- An exterior tensor may use a shared boundary bit but no tube-internal bit. -/
theorem tubeBondEquiv_outside (k : OutsideVertex a) (vertical pos : Bool) (i : Fin t)
    (b : TubeInsideBond r) :
    tubeBondEquiv a (torusLeg k.val vertical pos) ≠ .inr (i, .inr b) := by
  intro h
  obtain ⟨p, d, hp⟩ := tubeInsideBond_leg b pos
  rw [← hp, ← tubeBondEquiv_leg a i p d pos] at h
  exact k.property ⟨(i, p), (torusLeg_eq ((tubeBondEquiv a).injective h)).symm⟩

/-- The tube exposes exactly the `2n+10` binary indices of the manuscript. -/
theorem tubeBoundaryBond_card (r : ℕ) :
    Fintype.card (TubeBoundaryBond r) = 2 * (2 * r + 6) + 10 := by
  simp [TubeBoundaryBond]
  omega

theorem tubeInsideBond_card (r : ℕ) :
    Fintype.card (TubeInsideBond r) = (2 * r + 5) * 5 + (2 * r + 6) * 4 := by
  simp [TubeInsideBond]

end

end PEPSProofs.SignedLocalProduct
