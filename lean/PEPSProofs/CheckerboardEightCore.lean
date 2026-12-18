import PEPSProofs.CheckerboardEightSquare
import PEPSProofs.CheckerboardEightOrdinary
import PEPSProofs.ReadoutDeletionEightShapeLeafTariff

/-! The two fourth moments of an actual exterior component, conditional on
the ordinary dimer estimate. Record the exact true-edge correction at the remaining leaves. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open TNLean.PEPS (TorusVertex torusGraph)
open CheckerboardNine (Paid)

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem core_edges (S C : Finset TV) (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood Γ S)
    (h : ∀ u ∈ closedSupportNeighborhood Γ S \ C,
      readoutEightEarlierDegree Γ (closedSupportNeighborhood Γ S) u = 1) :
    let W := closedSupportNeighborhood Γ S
    readoutEightInducedEdgeCount Γ C + (W \ C).card = readoutEightInducedEdgeCount Γ W := by
  intro W
  have hd (X : Finset TV) :
      supportBoundaryCount Γ X + 2 * readoutEightInducedEdgeCount Γ X = 4 * X.card := by
    calc
      _ = ∑ v ∈ X, (Γ).degree v := supportBoundaryCount_add_twice_internal Γ X
      _ = _ := by simp [torus_degree_four, Nat.mul_comm]
  have hp : supportBoundaryCount Γ C + 2 * (W \ C).card = supportBoundaryCount Γ W :=
    readoutEight_boundary_core_add_leaves Γ S C hSC hCW torus_degree_four h
  have hn : (W \ C).card + C.card = W.card := Finset.card_sdiff_add_card_eq_card hCW
  have := hd C
  have := hd W
  omega

theorem chosen_core (hD : 8 ≤ D) (hL : 4 ≤ L) (H K : Finset TV) (hHK : H ⊆ K)
    (y : H → Fin 2) (B S : Finset TV) (v : TV) (hv : v ∈ B) (hs : S ∈ exteriorRootComponents Γ B v)
    (hd : DimerBound Γ D H K y B) :
    let W := closedSupportNeighborhood Γ S
    ∃ C : Finset TV, S ⊆ C ∧ C ⊆ W ∧
      (∀ u ∈ W \ C, readoutEightEarlierDegree Γ W u = 1) ∧
      readoutEightInducedEdgeCount Γ C + (W \ C).card = readoutEightInducedEdgeCount Γ W ∧
      Paid Γ D H y B ∅ C (startCost D *
        blockFee C.card (readoutEightInducedEdgeCount Γ C) (C ∩ K).card) := by
  intro W
  obtain ⟨P, T, order, _, _, _, hstart, hSC, hCW, hr, ha, hs₀, ht₀, hl⟩ :=
    start_order hD hL H y B S v hv hs
  refine ⟨P.sites ∪ T, hSC, hCW, hl, core_edges S _ hSC hCW hl, ?_⟩
  have hp := ordinary_order hD hHK hd order hr hs₀ ht₀
  have hb := core_price K order hr ha torus_degree_four hs₀ ht₀
  exact hstart.append (by omega) (Finset.empty_subset _) Finset.subset_union_left
    (hp.mono hb) (startCost_pos _).le

end PEPSProofs.ReadoutBorn.CheckerboardEight
