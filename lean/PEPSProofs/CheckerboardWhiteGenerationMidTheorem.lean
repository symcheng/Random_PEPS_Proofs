import PEPSProofs.CheckerboardWhiteGenerationMidThreeArm0
import PEPSProofs.CheckerboardWhiteGenerationMidThreeArm1
import PEPSProofs.CheckerboardWhiteGenerationMidThreeArm2
import PEPSProofs.CheckerboardWhiteGenerationMidThreeArm3
import PEPSProofs.CheckerboardWhiteGenerationMidOppositeTwoArmA
import PEPSProofs.CheckerboardWhiteGenerationMidOppositeTwoArmB
import PEPSProofs.CheckerboardWhiteGenerationMidRemainingArms

/-! Exact arithmetic at an endpoint with a half-plane king mask. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private theorem whiteMid_threeArm_chunks (i : ℕ) (hi : i < 23) (block : Fin 2) :
    checkedWhiteMidIndexChunk 0 i block = true := by
  by_cases h0 : i < 6
  · exact whiteMid_threeArm_chunks0 ⟨i,h0⟩ block
  by_cases h1 : i < 12
  · have h := whiteMid_threeArm_chunks1 ⟨i - 6,by omega⟩ block
    change checkedWhiteMidIndexChunk 0 (i - 6 + 6) block = true at h
    rwa [show i - 6 + 6 = i by omega] at h
  by_cases h2 : i < 18
  · have h := whiteMid_threeArm_chunks2 ⟨i - 12,by omega⟩ block
    change checkedWhiteMidIndexChunk 0 (i - 12 + 12) block = true at h
    rwa [show i - 12 + 12 = i by omega] at h
  have h := whiteMid_threeArm_chunks3 ⟨i - 18,by omega⟩ block
  change checkedWhiteMidIndexChunk 0 (i - 18 + 18) block = true at h
  rwa [show i - 18 + 18 = i by omega] at h

private theorem whiteMid_index_chunks (c : Fin 8) (i : ℕ) (hi : i < (whiteMidNewPatterns c).length)
    (block : Fin 2) : checkedWhiteMidIndexChunk c i block = true := by
  fin_cases c
  · exact whiteMid_threeArm_chunks i hi block
  · exact whiteMid_adjacentTwoArm_chunks 1 (by decide) ⟨i,hi⟩ block
  · exact whiteMid_oppositeTwoArm_2_chunks ⟨i,hi⟩ block
  · have : i < 1 := hi
    have h : i = 0 := by omega
    subst i
    exact whiteMid_oneArm_chunks 3 (by decide) block
  · exact whiteMid_adjacentTwoArm_chunks 4 (by decide) ⟨i,hi⟩ block
  · exact whiteMid_oppositeTwoArm_5_chunks ⟨i,hi⟩ block
  · have : i < 1 := hi
    have h : i = 0 := by omega
    subst i
    exact whiteMid_oneArm_chunks 6 (by decide) block
  · have : i < 1 := hi
    have h : i = 0 := by omega
    subst i
    exact whiteMid_oneArm_chunks 7 (by decide) block

private theorem whiteMid_new_chunks (c : Fin 8) (indices : List ℕ)
    (hi : indices ∈ whiteMidNewPatterns c) (block : Fin 2) :
    checkedWhiteMidChunk c indices block = true := by
  obtain ⟨i,hRange,hGet⟩ := List.mem_iff_getElem.mp hi
  have h := whiteMid_index_chunks c i hRange block
  unfold checkedWhiteMidIndexChunk at h
  rwa [getElem!_pos (whiteMidNewPatterns c) i hRange,hGet] at h

private theorem whiteMid_new_count_bound (c : Fin 8) :
    ((whiteMidNewPatterns c).all fun indices ↦ decide ((whiteFourSelection c indices).count false ≤ 5)) = true := by
  fin_cases c <;> decide +kernel

private theorem whiteMid_new_price_le (c : Fin 8) (indices : List ℕ) (flags : List ℕ)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hNew : indices ∈ whiteMidNewPatterns c)
    (hEq : flags.map (· == 1) = whiteFourSelection c indices) :
    ∃ cost, generationLocalPrice c 4 flags = some cost ∧ cost ≤ 9973808608969 := by
  obtain ⟨mask,hm,hDecoded⟩ := whiteTriangle_encode flags hFlags
  rw [hEq] at hm hDecoded
  have hCount := of_decide_eq_true (List.all_eq_true.mp (whiteMid_new_count_bound c) indices hNew)
  have hPower : 2 ^ (whiteFourSelection c indices).count false ≤ 32 := by
    change _ ≤ 2 ^ 5
    exact Nat.pow_le_pow_right (by decide) hCount
  let block : Fin 2 := ⟨mask / 16, by omega⟩
  have hChecked := whiteMid_new_chunks c indices hNew block
  unfold checkedWhiteMidChunk at hChecked
  have hCost := List.all_eq_true.mp hChecked (mask % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hDecomp : 16 * block.val + mask % 16 = mask := by dsimp [block]; omega
  rw [hDecomp, ite_eq_left hm, hDecoded] at hCost
  cases hPrice : generationLocalPrice c 4 flags with
  | none => rw [hPrice] at hCost; contradiction
  | some cost => rw [hPrice] at hCost; exact ⟨cost,rfl,of_decide_eq_true hCost⟩

/-- All valid flags projected from a half-plane king mask have the exact
fifth-row bound, even with additional far white spectators. -/
theorem whiteMid_price_le (c : Fin 8) (mask : ℕ) (flags : List ℕ)
    (hMask : mask ∈ whiteMidMasks) (hLength : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hVisible : flags.map (· == 1) = whiteFourVisible c mask)
    {m : ℕ} (hm : 5 ≤ m) :
    ∃ cost, generationLocalPrice c (m-1) flags = some cost ∧ cost ≤ 9973808608969 := by
  rcases whiteMid_mask_cover c mask hMask with ⟨previous,hPrev,hSame⟩ | ⟨indices,hNew,hSame⟩
  · obtain ⟨x,hX,hBound⟩ := whiteFour_price_le c previous flags hPrev hLength hFlags (hVisible.trans hSame)
    obtain ⟨cost,hCost,hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := m-1) (by decide) (by omega) hX
    exact ⟨cost,hCost,hMono.trans (hBound.trans (by decide))⟩
  · obtain ⟨x,hX,hBound⟩ := whiteMid_new_price_le c indices flags hFlags hNew (hVisible.trans hSame)
    obtain ⟨cost,hCost,hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := m-1) (by decide) (by omega) hX
    exact ⟨cost,hCost,hMono.trans hBound⟩

/-- The upper bound for the half-plane row is attained with five white
endpoints. -/
theorem whiteMid_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (mask m : ℕ) (flags : List ℕ),
      5 ≤ m ∧ mask ∈ whiteMidMasks ∧ flags.length = (generationOuterPositions c).length ∧
      (∀ f ∈ flags, f ≤ 2) ∧ flags.map (· == 1) = whiteFourVisible c mask ∧
      generationLocalPrice c (m-1) flags = some cost} 9973808608969 := by
  constructor
  · refine ⟨7,5,5,[0,1,1],by decide,whiteMid_price_witness.1,by decide,?_,
      whiteMid_price_witness.2.1,whiteMid_price_witness.2.2⟩
    intro f hf
    simp at hf
    omega
  · intro cost h
    obtain ⟨c,mask,m,flags,hm,hMask,hLength,hFlags,hVisible,hPrice⟩ := h
    obtain ⟨bound,hBound,hLe⟩ := whiteMid_price_le c mask flags hMask hLength hFlags hVisible hm
    exact (Option.some.inj (hPrice.symm.trans hBound)).trans_le hLe

end PEPSProofs.CheckerboardWhiteGeneration
