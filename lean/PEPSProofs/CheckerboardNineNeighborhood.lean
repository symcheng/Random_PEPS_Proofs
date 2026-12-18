import PEPSProofs.CheckerboardLeafCount
import PEPSProofs.ReadoutDeletionEightCostTorus
import PEPSProofs.ReadoutDeletionEightShapePerimeter

/-! Independent-set packing on the closed support neighborhood in ext:thm:directprofiles. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

/-- Core points, core boundary, marked core points, true leaves in the
order and marked true leaves, before replacing counts by shape bounds. -/
def orderFee (c p u t v : ℕ) : ℝ :=
  (1032409 / 1000000 : ℝ) ^ c * (1013760 / 1000000 : ℝ) ^ ((p : ℝ) / 2) *
    (1023791 / 1000000 : ℝ) ^ u * (1191177 / 1000000 : ℝ) ^ t * (1101947 / 1000000 : ℝ) ^ v

/-- The deletion terms in the window score, with the outside edges
counted once, independently of the choice of the starting square. -/
def feeLog (n β b e l : ℕ) : ℝ :=
  ((n : ℝ) + β) * Real.log (1032409 / 1000000) +
    (4 * (β : ℝ) - b - 2 * e) / 2 * Real.log (1013760 / 1000000) +
    (l : ℝ) * Real.log ((1191177 / 1000000) / ((1032409 / 1000000) * (1013760 / 1000000))) +
    ((n : ℝ) / 2 + β - (b : ℝ) / 8 - (e : ℝ) / 4) * Real.log (1023791 / 1000000) +
    (l : ℝ) * Real.log (1101947 / 1023791)

theorem fee_bound {n β b e l c p u t v : ℕ}
    (hc : c + t = n + β) (hp : p + 2 * t + b + 2 * e = 4 * β)
    (hu : 8 * (u + v) + b + 2 * e ≤ 4 * n + 8 * β) (ht : t ≤ l) (hv : v ≤ t) :
    Real.log (orderFee c p u t v) ≤ feeLog n β b e l := by
  have h₁ := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ l by exact_mod_cast ht)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (1191177 / 1000000) /
      ((1032409 / 1000000) * (1013760 / 1000000))))
  have h₂ := mul_le_mul_of_nonneg_right (show (v : ℝ) ≤ l by exact_mod_cast hv.trans ht)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (1101947 / 1000000) / (1023791 / 1000000)))
  have h₃ := mul_le_mul_of_nonneg_right
    (show 8 * ((u : ℝ) + v) + b + 2 * e ≤ 4 * n + 8 * (β : ℝ) by exact_mod_cast hu)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1023791 / 1000000))
  have h₄ := congrArg (· * Real.log (1032409 / 1000000))
    (show (c : ℝ) + t = n + (β : ℝ) by exact_mod_cast hc)
  have h₅ := congrArg (· * Real.log (1013760 / 1000000))
    (show (p : ℝ) + 2 * t + b + 2 * e = 4 * (β : ℝ) by exact_mod_cast hp)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h₁
  rw [Real.log_div (by positivity) (by positivity)] at h₂
  unfold orderFee feeLog
  rw [show (1101947 / 1023791 : ℝ) = (1101947 / 1000000) / (1023791 / 1000000) by norm_num]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 1013760 / 1000000)]
  rw [Real.log_div (by positivity : (1191177 / 1000000 : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity : (1101947 / 1000000 : ℝ) ≠ 0) (by positivity)]
  linarith only [h₁, h₂, h₃, h₄, h₅]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def ringEdges (S : Finset TV) : ℕ :=
  ((Γ).induce (neighborhoodRing Γ S : Set TV)).edgeFinset.card

theorem neighborhood_counts {X : Finset TV}
    (hX : ∀ u ∈ X, ∀ w ∈ X, ¬(Γ).Adj u w) (S : Finset TV) :
    let W := closedSupportNeighborhood Γ S
    let β := (neighborhoodRing Γ S).card
    let b := supportBoundaryCount Γ S
    W.card = S.card + β ∧ supportBoundaryCount Γ W + b + 2 * ringEdges S = 4 * β ∧
    8 * (W ∩ X).card + b + 2 * ringEdges S ≤ 4 * S.card + 8 * β := by
  intro W β b
  have hd : Disjoint S (neighborhoodRing Γ S) := by
    refine Finset.disjoint_left.mpr fun x hx h ↦ ?_
    obtain ⟨_, _, h'⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_sdiff.mp h').2 hx
  have hw : W.card = S.card + β := Finset.card_union_of_disjoint hd
  have hp : supportBoundaryCount Γ W + b + 2 * ringEdges S = 4 * β :=
    readoutEight_ring_degree_identity Γ S torus_degree_four
  have ht : 4 * W.card ≤ 8 * (W \ X).card + supportBoundaryCount Γ W :=
    (Nat.le_add_right _ _).trans (checkerboard_leafCount hX W).2.2
  have hm := Finset.card_sdiff_add_card_inter W X
  exact ⟨hw, hp, by omega⟩

/-- This applies to any core, including one grown from a prescribed seed. -/
theorem fee_of_core {X S C : Finset TV}
    (hX : ∀ u ∈ X, ∀ w ∈ X, ¬(Γ).Adj u w) (hSC : S ⊆ C)
    (hCW : C ⊆ closedSupportNeighborhood Γ S)
    (hLeaves : ∀ v ∈ closedSupportNeighborhood Γ S \ C,
      readoutEightEarlierDegree Γ (closedSupportNeighborhood Γ S) v = 1) :
    let W := closedSupportNeighborhood Γ S
    let T := W \ C
    orderFee C.card (supportBoundaryCount Γ C) (C ∩ X).card T.card (T ∩ X).card ≤
      Real.exp (feeLog S.card (neighborhoodRing Γ S).card (supportBoundaryCount Γ S)
        (ringEdges S) (readoutEightTrueLeafCount S)) := by
  intro W T
  obtain ⟨hw, hp, hm⟩ := neighborhood_counts hX S
  have hc : T.card + C.card = W.card := Finset.card_sdiff_add_card_eq_card hCW
  have hb : supportBoundaryCount Γ C + 2 * T.card = supportBoundaryCount Γ W :=
    readoutEight_boundary_core_add_leaves Γ S C hSC hCW torus_degree_four hLeaves
  have hcount : (T ∩ X).card + (C ∩ X).card = (W ∩ X).card := by
    have he : T ∩ X = (W ∩ X) \ (C ∩ X) := by
      ext v
      simp only [T, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [he]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right hCW)
  have ht : T.card ≤ readoutEightTrueLeafCount S := by
    refine Finset.card_le_card fun v hv ↦ ?_
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hLeaves v hv⟩
  unfold W at hc hb hcount
  apply (Real.log_le_iff_le_exp (by unfold orderFee; positivity)).mp
  exact fee_bound (by omega) (by omega) (by omega) ht
    (Finset.card_le_card Finset.inter_subset_left)

theorem exterior_loss (S : Finset TV) (hS : ((Γ).induce (S : Set TV)).Connected) :
    2 * ((neighborhoodRing Γ S).card : ℝ) - supportBoundaryCount Γ S - ringEdges S ≤
      4 + 2 * (S.card : ℝ) / L := by
  have h := torus_closedNeighborhood_perimeter_le S (Classical.choice hS.nonempty) hS
  have he : (supportBoundaryCount Γ (closedSupportNeighborhood Γ S) : ℝ) +
      supportBoundaryCount Γ S + 2 * (ringEdges S : ℝ) = 4 * (neighborhoodRing Γ S).card := by
    unfold ringEdges
    exact_mod_cast readoutEight_ring_degree_identity Γ S torus_degree_four
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [he, h]

/-- Existence of an order with the required geometry. The seed is charged
separately when bounding the two Gaussian denominators. -/
theorem torus_fee {X : Finset TV} (hX : ∀ u ∈ X, ∀ w ∈ X, ¬(Γ).Adj u w)
    (S : Finset TV) (hn : 2 ≤ S.card) (hS : ((Γ).induce (S : Set TV)).Connected) :
    let W := closedSupportNeighborhood Γ S
    ∃ (C : Finset TV) (order : ReadoutEightCoreOrder Γ ∅ C),
      S ⊆ C ∧ C ⊆ W ∧ order.allPredecessors ∧
      order.tally.seedPairs = 1 ∧ order.tally.startupSingles = 2 ∧
      (∀ v ∈ W \ C, readoutEightEarlierDegree Γ W v = 1) ∧
      orderFee C.card (supportBoundaryCount Γ C) (C ∩ X).card (W \ C).card ((W \ C) ∩ X).card ≤
        Real.exp (feeLog S.card (neighborhoodRing Γ S).card (supportBoundaryCount Γ S)
          (ringEdges S) (readoutEightTrueLeafCount S)) := by
  intro W
  obtain ⟨C, order, hSC, hCW, hall, h₁, h₂, ht⟩ := readoutEight_torus_core_order S hn hS
  exact ⟨C, order, hSC, hCW, hall, h₁, h₂, ht, fee_of_core hX hSC hCW ht⟩

end PEPSProofs.ReadoutBorn.CheckerboardNine
