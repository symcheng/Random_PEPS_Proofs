import PEPSProofs.BiasConstantCounts
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! The sparse lift in `fd:eq:seven-turn-count`. Every exterior site
of the torus has at least one exterior preimage in the padded box. -/

open PEPSProofs.ReadoutBorn
open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj)

noncomputable section

namespace PEPSProofs.BiasConstant

def boxExcess {w h : ℕ} (B : Finset (SquareLatticeVertex w h)) : ℕ :=
  supportBoundaryCount (squareLatticeGraph w h) B - (neighborhoodRing (squareLatticeGraph w h) B).card

variable {L n : ℕ}

private def residue (o : ℤ) (n x : ℕ) : ZMod L := ((x : ℤ) + o - n : ℤ)

private theorem lift_residue_step (o : ℤ) (x : Fin (2 * n + 1))
    (hx : 0 < x.val) (hx' : x.val + 1 < 2 * n + 1) {z : ZMod L}
    (hz : residue o n x.val + 1 = z ∨ z + 1 = residue o n x.val) :
    ∃ y : Fin (2 * n + 1), (x.val + 1 = y.val ∨ y.val + 1 = x.val) ∧
      residue o n y.val = z := by
  rcases hz with hz | hz
  · refine ⟨⟨x.val + 1, hx'⟩, Or.inl rfl, ?_⟩
    rw [← hz]
    simp [residue]
    ring
  · refine ⟨⟨x.val - 1, by omega⟩, Or.inr (Nat.sub_add_cancel hx), ?_⟩
    apply add_right_cancel (b := (1 : ZMod L))
    rw [hz]
    simp [residue, Nat.cast_sub hx]
    ring

variable [NeZero L] [Fact (1 < L)]

private theorem lift_padded_neighbor (o : ℤ × ℤ)
    (B : Finset (SquareLatticeVertex (2 * n + 1) (2 * n + 1)))
    (hPad : HasCellPadding B) (x : B) (z : TorusVertex L L)
    (hz : (torusGraph L L).Adj (integerTorusProjection (unpackPlanarBox o n x.val)) z) :
    ∃ y, (squareLatticeGraph (2 * n + 1) (2 * n + 1)).Adj x.val y ∧
      integerTorusProjection (unpackPlanarBox o n y) = z := by
  obtain ⟨hx, hx', hy, hy'⟩ := hPad x.val x.property
  rw [torusGraph_adj] at hz
  rcases hz with ⟨he, hs⟩ | ⟨he, hs⟩
  · obtain ⟨u, hu, hproj⟩ := lift_residue_step o.1 x.val.1 hx hx' (z := z.1) hs
    exact ⟨(u, x.val.2), Or.inl ⟨rfl, hu⟩, Prod.ext hproj he⟩
  · obtain ⟨u, hu, hproj⟩ := lift_residue_step o.2 x.val.2 hy hy' (z := z.2) hs
    exact ⟨(x.val.1, u), Or.inr ⟨rfl, hu⟩, Prod.ext he hproj⟩

/-- An exterior site lifts along any incident boundary edge. Its preimage
cannot be occupied, since occupied cells project back into the support. -/
theorem ring_card_le_of_box_lift (o : ℤ × ℤ) (S : Finset (TorusVertex L L))
    (B : Finset (SquareLatticeVertex (2 * n + 1) (2 * n + 1)))
    (hPad : HasCellPadding B) (lift : S ≃ B)
    (hproj : ∀ a, integerTorusProjection (unpackPlanarBox o n (lift a).val) = a.val) :
    (neighborhoodRing (torusGraph L L) S).card ≤
      (neighborhoodRing (squareLatticeGraph (2 * n + 1) (2 * n + 1)) B).card := by
  let proj := integerTorusProjection (L := L) ∘ unpackPlanarBox o n
  let G := squareLatticeGraph (2 * n + 1) (2 * n + 1)
  have hSub : neighborhoodRing (torusGraph L L) S ⊆ (neighborhoodRing G B).image proj := by
    intro z hz
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hadj, hout⟩ := Finset.mem_sdiff.mp h
    let x := lift ⟨a, ha⟩
    obtain ⟨y, hy, he⟩ := lift_padded_neighbor o B hPad x z (by
      rw [show integerTorusProjection (unpackPlanarBox o n x.val) = a from hproj ⟨a, ha⟩]
      exact ((torusGraph L L).mem_neighborFinset a z).mp hadj)
    refine Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨x.val, x.property,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy, ?_⟩⟩, he⟩
    intro hyB
    obtain ⟨b, hb⟩ := lift.surjective ⟨y, hyB⟩
    apply hout
    rw [← he, ← show (lift b).val = y from congrArg Subtype.val hb, hproj]
    exact b.property
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

variable [Fact (2 < L)]

/-- The same injection controls the perimeter and the excess. In both
bounds the loss is at most twice the number of missing internal edges. -/
theorem exists_turn_lift (root : TorusVertex L L) (n : ℕ) :
    ∃ encode : RootedTorusSupport root n → ConnectedBoxSupport (2 * n + 1) (2 * n + 1) n,
      Function.Injective encode ∧ ∀ S,
        supportBoundaryCount (squareLatticeGraph (2 * n + 1) (2 * n + 1)) (encode S).val * L ≤
          supportBoundaryCount (torusGraph L L) S.val * L + 4 * n ∧
        boxExcess (encode S).val * L ≤ excess S.val * L + 4 * n := by
  obtain ⟨encode, hinj, hLift⟩ := exists_injective_torus_box_lift_with_coordinates root n
  refine ⟨encode, hinj, fun S ↦ ?_⟩
  obtain ⟨f, lift, hf, hLost, hCoords, hAdj⟩ := hLift S
  have hPad := (encode S).property.2.1
  have hRing := ring_card_le_of_box_lift (root.1.val, root.2.val) S.val (encode S).val hPad
    lift (fun a ↦ by rw [hCoords, hf])
  have hPer := Nat.mul_le_mul_right L
    (boxPerimeter_charge_of_sparse_lift S.val (encode S).val hPad f lift hf hAdj)
  rw [Nat.add_mul, Nat.mul_assoc 2] at hPer
  constructor
  · omega
  · unfold boxExcess excess
    rw [Nat.sub_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right L hRing
    omega

end PEPSProofs.BiasConstant
