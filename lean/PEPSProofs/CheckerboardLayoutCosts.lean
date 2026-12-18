import PEPSProofs.CheckerboardLayoutPick

/-! Only the two unrounded cost comparisons are needed for all rows. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardWhiteGeneration

open FrontierFive (Cut)
open CheckerboardStar
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

local notation "Pt" => ℤ × ℤ

def cbMatrixCosts (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)), c.blackSelected black = ∅ →
    (∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) →
    ∀ x ∈ c.selected.image Prod.fst, ∀ (i : Fin 8) (turns : Fin 4),
      (activeCase i).1 = c.profile x →
      ∀ ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns),
      ∀ (order : List Pt) (ho : order ∈ (activeCase i).2.sublists),
      let flags := whiteGeneration_actual_flags c x i turns
      let outer := cbTableSites i flags
      let empty := decide (spectators c x = ∅)
      let J := cbOrderInputs c x i turns ha order ho
      cbArmLocalMatrix c black x J (cbListPick (order.map (starTorusChart x turns))) ≤
        (cbLayoutMatrixRaw outer empty order : ℝ)

def cbLayerCosts (black : TV → Bool) : Prop :=
  ∀ (c : Cut (TG)), c.blackSelected black = ∅ →
    (∀ y ∈ c.selected.image Prod.fst, (c.freshNeighbors y).Nonempty) →
    ∀ x ∈ c.selected.image Prod.fst, ∀ (i : Fin 8) (turns : Fin 4),
      (activeCase i).1 = c.profile x →
      ∀ ha : c.freshNeighbors x = (activeCase i).2.toFinset.image (starTorusChart x turns),
      ∀ (order : List Pt) (ho : order ∈ (activeCase i).2.sublists),
      let flags := whiteGeneration_actual_flags c x i turns
      let outer := cbTableSites i flags
      let empty := decide (spectators c x = ∅)
      let J := cbOrderInputs c x i turns ha order ho
      ∀ (j : ℕ) (hj : j < order.length) (s : ℚ),
        cbLayerValue outer empty order order[j] (order.take j).reverse
          (cbBase outer (order.take j)) = some s →
        cbArmLocalScalar c black x J ((order.take j).toFinset.image (starTorusChart x turns))
          (starTorusChart x turns order[j]) ≤ (s : ℝ) * cbLayoutFar c (flags.count 1)

omit [Fact (2 < L)] in
theorem cbOrder_costs (hL : 5 ≤ L) (black : TV → Bool)
    (hm : cbMatrixCosts black) (hs : cbLayerCosts black) : cbTableOrders black := by
  intro c hw hf x hx i turns hp ha flags data hr
  have hrows := cbForest_recorded _ _ _ data hr
  have hmem := (List.forall₂_and_left (p := fun o ↦ o ∈ (activeCase i).2.sublists)
    _ _).mpr ⟨fun _ h ↦ h, hrows⟩
  refine hmem.imp ?_
  rintro order row ⟨ho, ss, hwalk, rfl⟩
  refine ⟨cbOrderInputs c x i turns ha order ho, cbOrder_image _ _, cbListPick (order.map (starTorusChart x turns)),
    cbRecorded_raw _ _ _ _ _ _ _ _ _ _ hwalk (cbOrder_card hL c x i turns ha order ho)
      (hm c hw hf x hx i turns hp ha order ho) ?_⟩
  intro j hj s he
  rw [cbOrder_layer hL black c x i turns ha order ho j hj]
  exact hs c hw hf x hx i turns hp ha order ho j.val hj s he

end PEPSProofs.ReadoutBorn
