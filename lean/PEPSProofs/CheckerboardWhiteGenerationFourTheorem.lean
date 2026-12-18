import PEPSProofs.CheckerboardWhiteGenerationFourEast
import PEPSProofs.CheckerboardWhiteGenerationFourMiddle
import PEPSProofs.CheckerboardWhiteGenerationFourWest
import PEPSProofs.CheckerboardWhiteGenerationFourOtherArms
import PEPSProofs.CheckerboardWhiteGenerationFourWitness
import PEPSProofs.CheckerboardWhiteGenerationThreeTheorem

/-! Exact local arithmetic for an admissible fourth-row anchor. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private theorem whiteFour_new_chunks (c : Fin 8) (indices : List ℕ)
    (h : indices ∈ whiteFourNewPatterns c) (block : Fin 2) :
    checkedWhiteFourChunk c indices block = true := by
  fin_cases c
  · change indices ∈ [[0,1,2],[0,1,3],[0,3],[0,5],[1,3,4],[2,6],[3,4,5],[3,5],[4,5,6]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact whiteFourChunks_0_0 block
    · exact whiteFourChunks_0_1 block
    · exact whiteFourChunks_0_2 block
    · exact whiteFourChunks_0_3 block
    · exact whiteFourChunks_0_4 block
    · exact whiteFourChunks_0_5 block
    · exact whiteFourChunks_0_6 block
    · exact whiteFourChunks_0_7 block
    · exact whiteFourChunks_0_8 block
  · change indices ∈ [[0,1,2],[0,1,3],[0,3],[1,3,4]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact whiteFourChunks_1_0 block
    · exact whiteFourChunks_1_1 block
    · exact whiteFourChunks_1_2 block
    · exact whiteFourChunks_1_3 block
  · change indices ∈ [[0,1,2],[0,4],[1,3],[2,5],[3,4,5]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact whiteFourChunks_2_0 block
    · exact whiteFourChunks_2_1 block
    · exact whiteFourChunks_2_2 block
    · exact whiteFourChunks_2_3 block
    · exact whiteFourChunks_2_4 block
  · change indices ∈ [[0,1,2]] at h
    obtain rfl := List.mem_singleton.mp h
    exact whiteFourChunks_3_0 block
  · change indices ∈ [[0,1,2],[0,1,3],[0,3],[1,3,4]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact whiteFourChunks_4_0 block
    · exact whiteFourChunks_4_1 block
    · exact whiteFourChunks_4_2 block
    · exact whiteFourChunks_4_3 block
  · change indices ∈ [[0,1,2],[0,4],[1,3],[2,5],[3,4,5]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact whiteFourChunks_5_0 block
    · exact whiteFourChunks_5_1 block
    · exact whiteFourChunks_5_2 block
    · exact whiteFourChunks_5_3 block
    · exact whiteFourChunks_5_4 block
  · change indices ∈ [[0,1,2]] at h
    obtain rfl := List.mem_singleton.mp h
    exact whiteFourChunks_6_0 block
  · change indices ∈ [[0,1,2]] at h
    obtain rfl := List.mem_singleton.mp h
    exact whiteFourChunks_7_0 block

private theorem whiteFour_new_count_bound (c : Fin 8) :
    ((whiteFourNewPatterns c).all fun indices ↦ decide ((whiteFourSelection c indices).count false ≤ 5)) = true := by
  fin_cases c <;> decide +kernel

private theorem whiteFour_new_price_le (c : Fin 8) (indices : List ℕ) (flags : List ℕ)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hNew : indices ∈ whiteFourNewPatterns c)
    (hEq : flags.map (· == 1) = whiteFourSelection c indices) :
    ∃ cost, generationLocalPrice c 3 flags = some cost ∧ cost ≤ 9719839789916 := by
  obtain ⟨mask,hm,hDecoded⟩ := whiteTriangle_encode flags hFlags
  rw [hEq] at hm hDecoded
  have hCount := of_decide_eq_true (List.all_eq_true.mp (whiteFour_new_count_bound c) indices hNew)
  have hPower : 2 ^ (whiteFourSelection c indices).count false ≤ 32 := by
    change _ ≤ 2 ^ 5
    exact Nat.pow_le_pow_right (by decide) hCount
  let block : Fin 2 := ⟨mask / 16, by omega⟩
  have hChecked := whiteFour_new_chunks c indices hNew block
  unfold checkedWhiteFourChunk at hChecked
  have hCost := List.all_eq_true.mp hChecked (mask % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hDecomp : 16 * block.val + mask % 16 = mask := by dsimp [block]; omega
  rw [hDecomp, ite_eq_left hm, hDecoded] at hCost
  cases hPrice : generationLocalPrice c 3 flags with
  | none => rw [hPrice] at hCost; contradiction
  | some cost => rw [hPrice] at hCost; exact ⟨cost,rfl,of_decide_eq_true hCost⟩

private theorem whiteFour_count_true (flags : List ℕ) :
    (flags.map (· == 1)).count true = flags.count 1 := by
  simp only [List.count_eq_countP, List.countP_map, beq_true, Function.comp_def]

/-- Every valid four-white local layout at one of the sufficient full king
masks obeys the exact fourth-row bound, with arbitrary deletions. -/
theorem whiteFour_price_le (c : Fin 8) (mask : ℕ) (flags : List ℕ)
    (hMask : mask ∈ whiteFourMasks)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hVisible : flags.map (· == 1) = whiteFourVisible c mask) :
    ∃ cost, generationLocalPrice c 3 flags = some cost ∧ cost ≤ 9719839789916 := by
  rcases whiteFour_mask_cover c mask hMask with hOne | ⟨hTwo,i,j,hSector,hMatch⟩ | ⟨indices,hNew,hMatch⟩
  · have hCount : flags.count 1 ≤ 1 := by rwa [← hVisible, whiteFour_count_true] at hOne
    obtain ⟨small, hSmall, hBound⟩ := whitePair_all_prices_le c flags hLen hFlags hCount
    obtain ⟨cost,hCost,hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := 3) (by decide) (by decide) hSmall
    exact ⟨cost,hCost,hMono.trans (hBound.trans (by decide))⟩
  · have hCount : flags.count 1 = 2 := by rwa [← hVisible, whiteFour_count_true] at hTwo
    obtain ⟨small,hSmall,hBound⟩ := whiteTriangle_all_prices_le c i j flags hSector hFlags hCount
      (hVisible.trans hMatch)
    obtain ⟨cost,hCost,hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := 3) (by decide) (by decide) hSmall
    exact ⟨cost,hCost,hMono.trans (hBound.trans (by decide))⟩
  · exact whiteFour_new_price_le c indices flags hFlags hNew (hVisible.trans hMatch)

/-- The fourth-row exact upper bound is attained by a local layout with
one outside spectator. -/
theorem whiteFour_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (mask : ℕ) (flags : List ℕ),
      mask ∈ whiteFourMasks ∧ flags.length = (generationOuterPositions c).length ∧
      (∀ f ∈ flags, f ≤ 2) ∧ flags.map (· == 1) = whiteFourVisible c mask ∧
      generationLocalPrice c 3 flags = some cost} 9719839789916 := by
  constructor
  · refine ⟨0,28,[0,0,1,0,0,0,1],by decide,by decide,?_,by decide,whiteFour_price_witness.2.2.2⟩
    intro f hf
    simp at hf
    omega
  · intro cost h
    obtain ⟨c,mask,flags,hMask,hLen,hFlags,hVisible,hPrice⟩ := h
    obtain ⟨bound,hBound,hLe⟩ := whiteFour_price_le c mask flags hMask hLen hFlags hVisible
    exact (Option.some.inj (hPrice.symm.trans hBound)).trans_le hLe

end PEPSProofs.CheckerboardWhiteGeneration
