import QICLean.ManyBody.Sites.Lattice.Square
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! A bounded complementary component has an occupied anchor immediately
to the left of its first cell. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

/-- A complementary component disjoint from the left frame has an
occupied left neighbor at its first cell in lexicographic order. -/
theorem exists_occupied_left_anchor (S : Finset (SquareLatticeVertex w h))
    (H : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent)
    (hFrame : ∀ x : H, 0 < x.val.val.1.val) :
    ∃ x : H, (∀ y : H, toLex x.val.val ≤ toLex y.val.val) ∧
      ∃ a ∈ S, a.1.val + 1 = x.val.val.1.val ∧ a.2 = x.val.val.2 ∧ toLex a < toLex x.val.val := by
  classical
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨u, hu⟩ := H.nonempty_supp
  obtain ⟨x, _, hFirst⟩ := Finset.exists_min_image (Finset.univ : Finset H)
    (fun x ↦ toLex x.val.val) ⟨⟨u, hu⟩, Finset.mem_univ _⟩
  let a : SquareLatticeVertex w h := (⟨x.val.val.1.val - 1, by have := x.val.val.1.isLt; omega⟩, x.val.val.2)
  have hstep : a.1.val + 1 = x.val.val.1.val := by
    dsimp only [a]
    have := hFrame x
    omega
  have hLeft : toLex a < toLex x.val.val := by
    change Prod.Lex (· < ·) (· < ·) a x.val.val
    exact Prod.Lex.left _ _ (show a.1.val < x.val.val.1.val by omega)
  have edge : (squareLatticeGraph w h).Adj a x.val.val := by
    have hIn : a.1.val + 1 < w := hstep ▸ x.val.val.1.isLt
    have he := squareLatticeGraph_adj_right a.1 a.2 hIn
    have heq : ((⟨a.1.val + 1, hIn⟩, a.2) : SquareLatticeVertex w h) = x.val.val :=
      Prod.ext (Fin.ext hstep) rfl
    rwa [heq] at he
  have haS : a ∈ S := by
    by_contra ha
    let ax : ↥((S : Set (SquareLatticeVertex w h))ᶜ) := ⟨a, ha⟩
    have e : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Adj x.val ax :=
      edge.symm
    have haH : ax ∈ H := H.mem_supp_of_adj_mem_supp x.property e
    exact (not_le_of_gt hLeft) (hFirst ⟨ax, haH⟩ (Finset.mem_univ _))
  exact ⟨x, fun y ↦ hFirst y (Finset.mem_univ _), a, haS, hstep, rfl, hLeft⟩


private def leftFrameCell (S : Finset (SquareLatticeVertex w h)) (hw : 0 < w)
    (hS : ∀ x ∈ S, 0 < x.1.val) (y : Fin h) : ↥((S : Set (SquareLatticeVertex w h))ᶜ) :=
  ⟨(⟨0, hw⟩, y), fun hm ↦ Nat.lt_irrefl 0 (hS _ hm)⟩

private theorem leftFrame_connected (S : Finset (SquareLatticeVertex w h)) (hw : 0 < w) (hh : 0 < h)
    (hS : ∀ x ∈ S, 0 < x.1.val) (y : Fin h) :
    ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Reachable
      (leftFrameCell S hw hS ⟨0, hh⟩) (leftFrameCell S hw hS y) := by
  induction hy : y.val using Nat.recOn generalizing y with
  | zero =>
    obtain rfl : y = ⟨0, hh⟩ := Fin.ext hy
    exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    let y₀ : Fin h := ⟨k, by have := y.isLt; omega⟩
    have hNext : y₀.val + 1 < h := by
      change k.succ < h
      exact hy ▸ y.isLt
    have e := squareLatticeGraph_adj_up (⟨0, hw⟩ : Fin w) y₀ hNext
    have heq : (⟨y₀.val + 1, hNext⟩ : Fin h) = y := Fin.ext (show k + 1 = y.val from hy.symm)
    rw [heq] at e
    exact (ih y₀ rfl).trans
      (show ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Adj
        (leftFrameCell S hw hS y₀) (leftFrameCell S hw hS y) from e).reachable

/-- In a box with empty left padding, any hole component other than the
one containing the frame has an occupied anchor at the left of its first cell. -/
theorem exists_occupied_left_anchor_of_not_exterior (S : Finset (SquareLatticeVertex w h))
    (hw : 0 < w) (hh : 0 < h) (hS : ∀ x ∈ S, 0 < x.1.val)
    (H : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).ConnectedComponent)
    (hNotExterior : H ≠ (((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).connectedComponentMk
      (leftFrameCell S hw hS ⟨0, hh⟩))) :
    ∃ x : H, (∀ y : H, toLex x.val.val ≤ toLex y.val.val) ∧
      ∃ a ∈ S, a.1.val + 1 = x.val.val.1.val ∧ a.2 = x.val.val.2 ∧ toLex a < toLex x.val.val := by
  apply exists_occupied_left_anchor S H
  intro x
  by_contra! hx
  have hZero : x.val.val.1.val = 0 := Nat.eq_zero_of_le_zero hx
  have hCoord : x.val = leftFrameCell S hw hS x.val.val.2 :=
    Subtype.ext (Prod.ext (Fin.ext hZero) rfl)
  have hReach : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Reachable
      (leftFrameCell S hw hS ⟨0, hh⟩) x.val := by
    rw [hCoord]
    exact leftFrame_connected S hw hh hS _
  exact hNotExterior (x.property.symm.trans (SimpleGraph.ConnectedComponent.sound hReach).symm)

end PEPSProofs.ReadoutBorn
