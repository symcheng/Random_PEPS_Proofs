import PEPSProofs.CheckerboardWhiteGenerationLarge

/-! The unrestricted large-row certificate for each one-arm cut. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem whiteLarge_oneArm_chunks (c : Fin 8) (hc : c = 3 ∨ c = 6 ∨ c = 7) (block : Fin 2) :
    checkedLargeRadixChunk c 3 block = true := by
  rcases hc with rfl | rfl | rfl <;> fin_cases block <;> decide +kernel

/-- The exact large-row bound for arbitrary ordinary, selected or deleted
outer sites at any one-arm cut. -/
theorem whiteLarge_oneArm_prices_le (c : Fin 8) (hc : c = 3 ∨ c = 6 ∨ c = 7) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) {m : ℕ} (hm : 22 ≤ m) :
    ∃ cost, generationLocalPrice c (m - 1) flags = some cost ∧ cost ≤ 9684626851690 := by
  apply whiteLarge_price_le_of_chunks c 3 flags (by decide) hLen (fun f hf ↦ by have := hFlags f hf; omega) hm
  intro block hBlock
  have h : 3 ^ (generationOuterPositions c).length = 27 := by
    rcases hc with rfl | rfl | rfl <;> decide +kernel
  rw [h] at hBlock
  exact whiteLarge_oneArm_chunks c hc ⟨block, by omega⟩

end PEPSProofs.CheckerboardWhiteGeneration
