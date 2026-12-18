import PEPSProofs.ReadoutContourCountBoundary
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Four-direction bookkeeping for an actual finite dual grid. Corners
of a box with width w and height h are a (w+1)-by-(h+1) lattice. -/

open scoped BigOperators
open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

abbrev DualCorner (w h : ℕ) := SquareLatticeVertex (w + 1) (h + 1)

variable {w h : ℕ}

/-- The corner reached by one unit move, if it is still in the box.
Directions 0, 1, 2, 3 are east, west, north, south. -/
def dualNeighbor (v : DualCorner w h) (d : Fin 4) : Option (DualCorner w h) :=
  if d = 0 then
    if hv : v.1.val < w then some (⟨v.1.val + 1, by omega⟩, v.2) else none
  else if d = 1 then
    if 0 < v.1.val then some (⟨v.1.val - 1, by have := v.1.isLt; omega⟩, v.2) else none
  else if d = 2 then
    if hv : v.2.val < h then some (v.1, ⟨v.2.val + 1, by omega⟩) else none
  else
    if 0 < v.2.val then some (v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩) else none

private def directionRel (v u : DualCorner w h) (d : Fin 4) : Prop :=
  if d = 0 then v.1.val + 1 = u.1.val ∧ v.2.val = u.2.val
  else if d = 1 then u.1.val + 1 = v.1.val ∧ v.2.val = u.2.val
  else if d = 2 then v.2.val + 1 = u.2.val ∧ v.1.val = u.1.val
  else u.2.val + 1 = v.2.val ∧ v.1.val = u.1.val

private theorem dualNeighbor_spec (v u : DualCorner w h) (d : Fin 4) :
    dualNeighbor v d = some u ↔ directionRel v u d := by
  fin_cases d <;> norm_num [dualNeighbor, directionRel]
  · constructor
    · rintro ⟨_, he⟩
      have h₁ := congrArg (fun a : DualCorner w h ↦ a.1.val) he
      have h₂ := congrArg (fun a : DualCorner w h ↦ a.2.val) he
      exact ⟨h₁, h₂⟩
    · rintro ⟨hx, hy⟩
      refine ⟨?_, Prod.ext (Fin.ext hx) (Fin.ext hy)⟩
      have := u.1.isLt
      omega
  · constructor
    · rintro ⟨hv, he⟩
      have hx := congrArg (fun a : DualCorner w h ↦ a.1.val) he
      change v.1.val - 1 = u.1.val at hx
      change 0 < v.1.val at hv
      have hy := congrArg (fun a : DualCorner w h ↦ a.2.val) he
      exact ⟨by omega, hy⟩
    · rintro ⟨hx, hy⟩
      refine ⟨?_, Prod.ext (Fin.ext ?_) (Fin.ext hy)⟩
      · change 0 < v.1.val
        omega
      · change v.1.val - 1 = u.1.val
        omega
  · constructor
    · rintro ⟨_, he⟩
      have h₁ := congrArg (fun a : DualCorner w h ↦ a.1.val) he
      have h₂ := congrArg (fun a : DualCorner w h ↦ a.2.val) he
      exact ⟨h₂, h₁⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, Prod.ext (Fin.ext hx) (Fin.ext hy)⟩
      have := u.2.isLt
      omega
  · constructor
    · rintro ⟨hv, he⟩
      have hy := congrArg (fun a : DualCorner w h ↦ a.2.val) he
      change v.2.val - 1 = u.2.val at hy
      change 0 < v.2.val at hv
      have hx := congrArg (fun a : DualCorner w h ↦ a.1.val) he
      exact ⟨by omega, hx⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, Prod.ext (Fin.ext hx) (Fin.ext ?_)⟩
      · change 0 < v.2.val
        omega
      · change v.2.val - 1 = u.2.val
        omega

private theorem directionRel_unique {v u : DualCorner w h} {d e : Fin 4}
    (hd : directionRel v u d) (he : directionRel v u e) : d = e := by
  fin_cases d <;> fin_cases e <;> simp [directionRel] at hd he ⊢ <;> omega

private theorem exists_direction {v u : DualCorner w h} (e : (squareLatticeGraph (w + 1) (h + 1)).Adj v u) :
    ∃ d : Fin 4, dualNeighbor v d = some u := by
  rw [squareLatticeGraph_adj] at e
  rcases e with ⟨h, hx | hx⟩ | ⟨h, hy | hy⟩
  · exact ⟨0, (dualNeighbor_spec v u 0).mpr (by simp [directionRel, h, hx])⟩
  · exact ⟨1, (dualNeighbor_spec v u 1).mpr (by simp [directionRel, h, hx])⟩
  · exact ⟨2, (dualNeighbor_spec v u 2).mpr (by simp [directionRel, h, hy])⟩
  · exact ⟨3, (dualNeighbor_spec v u 3).mpr (by simp [directionRel, h, hy])⟩

/-- The bit of a retained edge in a given direction, zero outside the box. -/
def dualNeighborBit (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (v : DualCorner w h) (d : Fin 4) : ZMod 2 :=
  match dualNeighbor v d with
  | none => 0
  | some u => if G.Adj v u then 1 else 0

/-- Counting the four directions gives the degree parity of a subgraph of
the finite square grid. -/
theorem dualDegree_cast_eq_sum (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (hG : G ≤ squareLatticeGraph (w + 1) (h + 1)) (v : DualCorner w h) :
    (G.degree v : ZMod 2) = ∑ d : Fin 4, dualNeighborBit G v d := by
  classical
  let K : Finset (Fin 4) := Finset.univ.filter fun d ↦ ∃ u, dualNeighbor v d = some u ∧ G.Adj v u
  have hK (d) : d ∈ K ↔ ∃ u, dualNeighbor v d = some u ∧ G.Adj v u := by simp [K]
  choose target htarget hAdj using fun d (hd : d ∈ K) ↦ (hK d).mp hd
  have hDeg : K.card = G.degree v := by
    rw [SimpleGraph.degree]
    refine Finset.card_bij target ?_ ?_ ?_
    · exact fun d hd ↦ (G.mem_neighborFinset v (target d hd)).mpr (hAdj d hd)
    · intro d hd e he hub
      have h₁ := (dualNeighbor_spec v (target d hd) d).mp (htarget d hd)
      have h₂ := (dualNeighbor_spec v (target e he) e).mp (htarget e he)
      exact directionRel_unique h₁ (hub.symm ▸ h₂)
    · intro u hu
      have hadj := (G.mem_neighborFinset v u).mp hu
      obtain ⟨d, hd⟩ := exists_direction (hG hadj)
      have hmem : d ∈ K := (hK d).mpr ⟨u, hd, hadj⟩
      exact ⟨d, hmem, Option.some.inj ((htarget d hmem).symm.trans hd)⟩
  have hBits (d) : dualNeighborBit G v d = if d ∈ K then 1 else 0 := by
    by_cases hd : d ∈ K
    · simp [dualNeighborBit, htarget d hd, hAdj d hd, hd]
    · cases hn : dualNeighbor v d with
      | none => simp [dualNeighborBit, hn, hd]
      | some u =>
        have hNo : ¬ G.Adj v u := fun ha ↦ hd ((hK d).mpr ⟨u, hn, ha⟩)
        simp [dualNeighborBit, hn, hd, hNo]
  rw [← hDeg]
  simp only [hBits, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

end PEPSProofs.ReadoutBorn
