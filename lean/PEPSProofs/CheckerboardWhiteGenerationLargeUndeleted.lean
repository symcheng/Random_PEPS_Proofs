import PEPSProofs.CheckerboardWhiteGenerationLargeThreeArmUndeleted

/-! The finite large-row bound for every layout with undeleted outer sites. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteLarge_twoArm_undeleted_chunks (c : Fin 8)
    (hc : c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5) (block : Fin 4) :
    checkedLargeRadixChunk c 2 block = true := by
  rcases hc with rfl | rfl | rfl | rfl <;> fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteLarge_oneArm_undeleted_chunk (c : Fin 8) (hc : c = 3 ∨ c = 6 ∨ c = 7) :
    checkedLargeRadixChunk c 2 0 = true := by
  rcases hc with rfl | rfl | rfl <;> decide +kernel

private theorem whiteLarge_undeleted_chunks (c : Fin 8) (block : ℕ)
    (hBlock : 16 * block < 2 ^ (generationOuterPositions c).length) :
    checkedLargeRadixChunk c 2 block = true := by
  by_cases hThree : c = 0
  · subst c
    have h : 2 ^ (generationOuterPositions (0 : Fin 8)).length = 128 := by decide +kernel
    rw [h] at hBlock
    exact whiteLarge_threeArm_undeleted_chunks ⟨block, by omega⟩
  by_cases hTwo : c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5
  · have h : 2 ^ (generationOuterPositions c).length ≤ 64 := by
      rcases hTwo with rfl | rfl | rfl | rfl <;> decide +kernel
    exact whiteLarge_twoArm_undeleted_chunks c hTwo ⟨block, by omega⟩
  have hOne : c = 3 ∨ c = 6 ∨ c = 7 := by fin_cases c <;> simp_all
  have h : 2 ^ (generationOuterPositions c).length = 8 := by
    rcases hOne with rfl | rfl | rfl <;> decide +kernel
  have hZero : block = 0 := by omega
  subst block
  exact whiteLarge_oneArm_undeleted_chunk c hOne

/-- With every outer site surviving, the exact large-row bound holds at every
endpoint for any number of total white endpoints at least 22. -/
theorem whiteLarge_undeleted_prices_le (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 1) {m : ℕ} (hm : 22 ≤ m) :
    ∃ cost, generationLocalPrice c (m - 1) flags = some cost ∧ cost ≤ 9684626851690 :=
  whiteLarge_price_le_of_chunks c 2 flags (by decide) hLen (fun f hf ↦ by have := hFlags f hf; omega)
    hm (whiteLarge_undeleted_chunks c)

/-- The maximum of the verified undeleted local prices at or above 22
endpoints equals the full-row reported value. -/
theorem whiteLarge_undeleted_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (m : ℕ) (flags : List ℕ),
      22 ≤ m ∧ flags.length = (generationOuterPositions c).length ∧
      (∀ f ∈ flags, f ≤ 1) ∧ generationLocalPrice c (m - 1) flags = some cost} 9684626851690 := by
  constructor
  · refine ⟨0,22,[0,1,1,0,1,0,1],by decide,by decide,?_,whiteLarge_attains⟩
    intro f hf
    simp at hf
    omega
  · intro cost h
    obtain ⟨c,m,flags,hm,hLen,hFlags,hPrice⟩ := h
    obtain ⟨bound, hVal, hBound⟩ := whiteLarge_undeleted_prices_le c flags hLen hFlags hm
    exact (Option.some.inj (hPrice.symm.trans hVal)).trans_le hBound

end PEPSProofs.CheckerboardWhiteGeneration
