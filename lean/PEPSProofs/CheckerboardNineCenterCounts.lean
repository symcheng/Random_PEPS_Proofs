import PEPSProofs.ReadoutDeletionEightShapeScore
import PEPSProofs.ReadoutDeletionEightCostTorus
import PEPSProofs.BiasConstantRingEdges
import PEPSProofs.ReadoutDeletionEightShapeTorusWord
import PEPSProofs.CheckerboardNineEuler

/-! Count the center terms of the independent D = 9 window on the actual torus. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

omit [Fact (2 < L)] in
theorem color_zero (S : Finset TV) (x : TV) :
    readoutEightTorusColor S x = 0 ↔ x ∈ neighborhoodRing Γ S := by
  by_cases h : x ∈ S
  · have hn : x ∉ neighborhoodRing Γ S := by
      intro ht
      obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_sdiff.mp hx).2 h
    simp [readoutEightTorusColor, h, hn]
  · simp [readoutEightTorusColor, closedSupportNeighborhood, h]

theorem neighbor_count (S : Finset TV) (x : TV) (c : Fin 3) :
    readoutEightWindowNeighborCount (readoutEightTorusWord S x) c =
      (((Γ).neighborFinset x).filter fun y ↦ readoutEightTorusColor S y = c).card := by
  let I := readoutEightWindowSides.toFinset
  let f := readoutEightTorusWindowVertex x
  let N := (Γ).neighborFinset x
  have h₄ : N.card = I.card := (torus_degree_four x).trans (by decide)
  have h : N = I.image f := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_le.trans_eq h₄.symm)
    intro y hy
    obtain ⟨j, hj, he⟩ := readoutEight_torusWindowVertex_contains_adj
      (((Γ).mem_neighborFinset x y).mp hy)
    exact Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr hj, he⟩
  have hinj : Set.InjOn f I := Finset.card_image_iff.mp (by rw [← h, h₄])
  unfold N I at h
  unfold I at hinj
  rw [h, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)),
    List.Nodup.card_eq_countP (by decide : readoutEightWindowSides.Nodup)]
  simp only [readoutEightWindowNeighborCount, readoutEightTorusWord, f, Bool.beq_eq_decide_eq]

omit [Fact (2 < L)] in
theorem sum_occupied (S : Finset TV) :
    ∑ x, readoutEightWindowOccupied (readoutEightTorusWord S x) = (S.card : ℤ) := by
  have h := readoutEight_torusColor_eq_one_iff S
  simp only [readoutEightWindowOccupied, readoutEightTorusWord, readoutEight_torusWindowVertex_center,
    h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

omit [Fact (2 < L)] in
theorem sum_outer (S : Finset TV) :
    ∑ x, readoutEightWindowOuter (readoutEightTorusWord S x) = ((neighborhoodRing Γ S).card : ℤ) := by
  have ho := color_zero S
  simp only [readoutEightWindowOuter, readoutEightTorusWord, readoutEight_torusWindowVertex_center,
    ho, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem sum_boundary (S : Finset TV) :
    ∑ x, readoutEightWindowBoundary (readoutEightTorusWord S x) =
      (supportBoundaryCount Γ S : ℤ) := by
  rw [BiasConstant.boundary_as_sum, Nat.cast_sum, ← Fintype.sum_ite_mem (neighborhoodRing Γ S)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [readoutEightWindowBoundary, neighbor_count]
  have ho := color_zero S
  simp only [readoutEightWindowOuter, readoutEightTorusWord, readoutEight_torusWindowVertex_center,
    ho, readoutEight_torusColor_eq_one_iff, Finset.filter_mem_eq_inter, ite_mul, one_mul, zero_mul]

theorem sum_hole_four (S : Finset TV) :
    ∑ x, readoutEightWindowHoleFour (readoutEightTorusWord S x) =
      ((isolatedHoles S).card : ℤ) := by
  rw [isolatedHoles, Finset.natCast_card_filter, ← Fintype.sum_ite_mem (neighborhoodRing Γ S)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc : ((Γ).neighborFinset x ∩ S).card = 4 ↔ (Γ).neighborFinset x ⊆ S := by
    rw [← show ((Γ).neighborFinset x).card = 4 from torus_degree_four x]
    exact ⟨fun h ↦ Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge),
      fun h ↦ congrArg Finset.card (Finset.inter_eq_left.mpr h)⟩
  rw [readoutEightWindowHoleFour, neighbor_count]
  have ho := color_zero S
  simp only [readoutEightWindowOuter, readoutEightTorusWord, readoutEight_torusWindowVertex_center,
    ho, readoutEight_torusColor_eq_one_iff, Finset.filter_mem_eq_inter]
  norm_cast
  simp only [hc]
  split_ifs <;> rfl

theorem free_neighbors (S : Finset TV) (x : TV) :
    readoutEightWindowNeighborCount (readoutEightTorusWord S x) 2 = 3 ↔
      readoutEightEarlierDegree Γ (closedSupportNeighborhood Γ S) x = 1 := by
  rw [neighbor_count]
  have hc₂ := readoutEight_torusColor_eq_two_iff S
  simp only [hc₂, Finset.filter_notMem_eq_sdiff,
    readoutEightEarlierDegree]
  have hc := Finset.card_sdiff_add_card_inter ((Γ).neighborFinset x) (closedSupportNeighborhood Γ S)
  have hn : ((Γ).neighborFinset x).card = 4 := torus_degree_four x
  omega

theorem sum_leaf (S : Finset TV) :
    ∑ x, readoutEightWindowLeaf (readoutEightTorusWord S x) = (readoutEightTrueLeafCount S : ℤ) := by
  rw [readoutEightTrueLeafCount, Finset.natCast_card_filter,
    ← Fintype.sum_ite_mem (closedSupportNeighborhood Γ S)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hf := free_neighbors S
  have ho := color_zero S
  simp only [readoutEightWindowLeaf, hf, readoutEightWindowOuter, readoutEightTorusWord,
    readoutEight_torusWindowVertex_center, color_zero]
  by_cases h : x ∈ S
  · have hs : (Γ).neighborFinset x ⊆ closedSupportNeighborhood Γ S := by
      intro y hy
      exact (mem_closedSupportNeighborhood_iff Γ).mpr
        (Or.inr ⟨x, h, ((Γ).mem_neighborFinset x y).mp hy⟩)
    have hd : readoutEightEarlierDegree Γ (closedSupportNeighborhood Γ S) x = 4 := by
      rw [readoutEightEarlierDegree, Finset.inter_eq_left.mpr hs]
      exact torus_degree_four x
    simp [hd]
  · have hx : x ∈ closedSupportNeighborhood Γ S ↔ x ∈ neighborhoodRing Γ S := by
      simp [closedSupportNeighborhood, h]
    simp only [hx]
    split_ifs <;> rfl

end PEPSProofs.ReadoutBorn.CheckerboardNine
