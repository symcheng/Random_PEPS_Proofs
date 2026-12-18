import PEPSProofs.CheckerboardWhiteGenerationLargeUndeleted

/-! The full white-generation numerical row at or above 22 endpoints. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- Every valid local layout at every white generation of at least
22 endpoints satisfies the manuscript's exact numerical bound. -/
theorem whiteLarge_all_prices_le (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) {m : ℕ} (hm : 22 ≤ m) :
    ∃ cost, generationLocalPrice c (m - 1) flags = some cost ∧ cost ≤ 9684626851690 := by
  by_cases hDeleted : 2 ∈ flags
  · obtain ⟨initial, hInitial, hBound⟩ := generationLocalPrice_deleted_le c flags hLen hDeleted
    obtain ⟨cost,hCost,hMono⟩ :=
      generationLocalPrice_moreOld_le c flags (old₂ := m - 1) (by decide) (by omega) hInitial
    exact ⟨cost,hCost,hMono.trans (hBound.trans (by decide))⟩
  · apply whiteLarge_undeleted_prices_le c flags hLen _ hm
    intro f hf
    have h := hFlags f hf
    have hNe : f ≠ 2 := fun he ↦ hDeleted (he ▸ hf)
    omega

/-- The unrestricted local price has the exact last-row maximum in units
of (10^{-13}), attained at 22 endpoints. -/
theorem whiteLarge_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (m : ℕ) (flags : List ℕ),
      22 ≤ m ∧ flags.length = (generationOuterPositions c).length ∧
      (∀ f ∈ flags, f ≤ 2) ∧ generationLocalPrice c (m - 1) flags = some cost} 9684626851690 := by
  constructor
  · refine ⟨0,22,[0,1,1,0,1,0,1],by decide,by decide,?_,whiteLarge_attains⟩
    intro f hf
    simp at hf
    omega
  · intro cost h
    obtain ⟨c,m,flags,hm,hLen,hFlags,hPrice⟩ := h
    obtain ⟨bound, hVal, hBound⟩ := whiteLarge_all_prices_le c flags hLen hFlags hm
    exact (Option.some.inj (hPrice.symm.trans hVal)).trans_le hBound

end PEPSProofs.CheckerboardWhiteGeneration
