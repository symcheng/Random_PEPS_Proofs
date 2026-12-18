import PEPSProofs.ReadoutContourCountFilled
import PEPSProofs.ReadoutContourCountBoxCode

/-! The empty frame selects the exterior component. Each other component
and the complement of the exterior are valid inputs to the polygon code. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

/-- The grid cells on the rectangular frame. -/
def IsCellOnFrame (a : SquareLatticeVertex w h) : Prop :=
  a.1.val = 0 ∨ a.1.val + 1 = w ∨ a.2.val = 0 ∨ a.2.val + 1 = h

private theorem padding_excludes_frame {S : Finset (SquareLatticeVertex w h)} (hPad : HasCellPadding S)
    {a : SquareLatticeVertex w h} (ha : IsCellOnFrame a) : a ∉ S := by
  intro h
  obtain ⟨hx, hx', hy, hy'⟩ := hPad a h
  unfold IsCellOnFrame at ha
  omega

private theorem not_frame_iff_interior (a : SquareLatticeVertex w h) :
    ¬ IsCellOnFrame a ↔ 0 < a.1.val ∧ a.1.val + 1 < w ∧ 0 < a.2.val ∧ a.2.val + 1 < h := by
  have hx := a.1.isLt
  have hy := a.2.isLt
  unfold IsCellOnFrame
  omega

private theorem reachable_along_axis {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n)
    (f : Fin n → V) (he : ∀ (i : Fin n) (hi : i.val + 1 < n), G.Adj (f i) (f ⟨i.val + 1, hi⟩)) (j : Fin n) :
    G.Reachable (f ⟨0, hn⟩) (f j) := by
  induction m : j.val using Nat.recOn generalizing j with
  | zero =>
    have e : j = ⟨0, hn⟩ := Fin.ext m
    subst j
    exact Reachable.rfl
  | succ k ih =>
    let i : Fin n := ⟨k, by have := j.isLt; omega⟩
    have hi : i.val + 1 < n := by change k.succ < n; exact m ▸ j.isLt
    have hEq : (⟨i.val + 1, hi⟩ : Fin n) = j := Fin.ext m.symm
    have e := he i hi
    rw [hEq] at e
    exact (ih i rfl).trans e.reachable

/-- In a padded box, every frame cell belongs to one empty component.
This identifies the actual exterior used in the perimeter partition. -/
theorem exists_boxExteriorComponent (S : Finset (SquareLatticeVertex w h))
    (hw : 0 < w) (hh : 0 < h) (hPad : HasCellPadding S) :
    ∃ E : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent,
      ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E := by
  let X := (S : Set (SquareLatticeVertex w h))ᶜ
  let G := (squareLatticeGraph w h).induce X
  let x₀ : Fin w := ⟨0, hw⟩
  let y₀ : Fin h := ⟨0, hh⟩
  let corner : X := ⟨(x₀, y₀), padding_excludes_frame hPad (Or.inl rfl)⟩
  let E := G.connectedComponentMk corner
  have row {y : Fin h} (hy : y.val = 0 ∨ y.val + 1 = h) (x : Fin w) :
      G.Reachable
        ⟨(x₀, y), padding_excludes_frame hPad (Or.inl rfl)⟩
        ⟨(x, y), padding_excludes_frame hPad (Or.inr (Or.inr hy))⟩ := by
    let f (xi : Fin w) : X := ⟨(xi, y), padding_excludes_frame hPad (Or.inr (Or.inr hy))⟩
    exact reachable_along_axis hw f (fun i hi ↦ squareLatticeGraph_adj_right i y hi) x
  have col {x : Fin w} (hx : x.val = 0 ∨ x.val + 1 = w) (y : Fin h) :
      G.Reachable
        ⟨(x, y₀), padding_excludes_frame hPad (Or.inr (Or.inr (Or.inl rfl)))⟩
        ⟨(x, y), padding_excludes_frame hPad (hx.imp_right Or.inl)⟩ := by
    let f (yi : Fin h) : X := ⟨(x, yi), padding_excludes_frame hPad (hx.imp_right Or.inl)⟩
    exact reachable_along_axis hh f (fun i hi ↦ squareLatticeGraph_adj_up x i hi) y
  refine ⟨E, ?_⟩
  rintro ⟨x, y⟩ hv
  have hReach : G.Reachable corner ⟨(x, y), padding_excludes_frame hPad hv⟩ := by
    rcases hv with hx | hx | hy | hy
    · have he : x = x₀ := Fin.ext hx
      subst x
      exact col (Or.inl rfl) y
    · exact (row (Or.inl rfl) x).trans (col (Or.inr hx) y)
    · have he : y = y₀ := Fin.ext hy
      subst y
      exact row (Or.inl rfl) x
    · exact (col (Or.inl rfl) y).trans (row (Or.inr hy) x)
  exact ⟨⟨(x, y), padding_excludes_frame hPad hv⟩, (ConnectedComponent.sound hReach).symm, rfl⟩

/-- A bounded hole has connected inside and outside and inherits the box
padding, so it has a pointed polygon code. -/
theorem hole_isSimpleBoxRegion
    (S : Finset (SquareLatticeVertex w h)) (hG : (squareLatticeGraph w h).Connected)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (E C : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent)
    (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E) (hCE : C ≠ E) :
    ∃ R : SimpleBoxRegion w h, (R.val : Set (SquareLatticeVertex w h)) = complementaryRegion C := by
  classical
  let H := (complementaryRegion C).toFinset
  have hEq : (H : Set (SquareLatticeVertex w h)) = complementaryRegion C := Set.coe_toFinset _
  have hPad : HasCellPadding H := by
    intro a ha
    apply (not_frame_iff_interior a).mp
    intro hF
    obtain ⟨u, hu, rfl⟩ := hFrame a hF
    have hC : u.val ∈ complementaryRegion C := Set.mem_toFinset.mp ha
    obtain ⟨v, hv, hvu⟩ := hC
    have he : v = u := Subtype.ext hvu
    subst v
    exact hCE (ConnectedComponent.eq_of_common_vertex hv hu)
  exact ⟨⟨H, hPad, hEq.symm ▸ complementaryRegion_connected C,
    hEq.symm ▸ complementaryRegion_compl_connected hG hS C⟩, hEq⟩

/-- Filling the holes gives a padded region with both phases connected. -/
theorem filled_isSimpleBoxRegion
    (S : Finset (SquareLatticeVertex w h)) (hG : (squareLatticeGraph w h).Connected)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (E : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent)
    (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E) :
    ∃ R : SimpleBoxRegion w h, (R.val : Set (SquareLatticeVertex w h)) = (complementaryRegion E)ᶜ := by
  classical
  let F := (complementaryRegion E)ᶜ.toFinset
  have hEq : (F : Set (SquareLatticeVertex w h)) = (complementaryRegion E)ᶜ := Set.coe_toFinset _
  have hPad : HasCellPadding F := by
    intro a ha
    exact (not_frame_iff_interior a).mp fun hF ↦ (Set.mem_toFinset.mp ha) (hFrame a hF)
  have hFc : ((squareLatticeGraph w h).induce (F : Set (SquareLatticeVertex w h))ᶜ).Connected := by
    rw [hEq, compl_compl]
    exact complementaryRegion_connected E
  exact ⟨⟨F, hPad, hEq.symm ▸ complementaryRegion_compl_connected hG hS E, hFc⟩, hEq⟩

end PEPSProofs.ReadoutBorn
