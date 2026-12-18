import PEPSProofs.CheckerboardWhiteGenerationPairEncoding
import PEPSProofs.CheckerboardWhiteGenerationTwoArmPairLayouts
import PEPSProofs.CheckerboardWhiteGenerationThreeArmPairAxial
import PEPSProofs.CheckerboardWhiteGenerationThreeArmPairDiagonal
import PEPSProofs.CheckerboardWhiteGenerationThreeArmPairOutside

/-! Exact finite arithmetic for the two-endpoint row in the white
generation certificate. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

private theorem whitePair_threeArm_layouts_le (spectator deleted : ℕ)
    (hs : spectator ≤ (generationOuterPositions 0).length)
    (hd : deleted < whitePairDeletionCount 0 spectator) :
    ∃ cost, generationWhitePairPrice 0 spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  have hs' := hs.trans (pairOuterLength_le 0)
  interval_cases spectator
  · exact whitePair_threeArm_axial_le 0 deleted (by decide) hd
  · exact whitePair_threeArm_diagonal_le 1 deleted (by decide) hd
  · exact whitePair_threeArm_diagonal_le 2 deleted (by decide) hd
  · exact whitePair_threeArm_axial_le 3 deleted (by decide) hd
  · exact whitePair_threeArm_diagonal_le 4 deleted (by decide) hd
  · exact whitePair_threeArm_axial_le 5 deleted (by decide) hd
  · exact whitePair_threeArm_diagonal_le 6 deleted (by decide) hd
  · exact whitePair_threeArm_outside_le deleted hd

/-- All arm geometries and all admissible spectator and deletion masks
have price at most (5504268740474/10^{13}). -/
theorem whitePair_all_layouts_le (c : Fin 8) (spectator deleted : ℕ)
    (hs : spectator ≤ (generationOuterPositions c).length)
    (hd : deleted < whitePairDeletionCount c spectator) :
    ∃ cost, generationWhitePairPrice c spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  fin_cases c
  · exact whitePair_threeArm_layouts_le spectator deleted hs hd
  · exact whitePair_twoArm_layouts_le 1 (by decide) spectator deleted hs hd
  · exact whitePair_twoArm_layouts_le 2 (by decide) spectator deleted hs hd
  · exact whitePair_oneArm_layouts_le 3 (by decide) spectator deleted hs hd
  · exact whitePair_twoArm_layouts_le 4 (by decide) spectator deleted hs hd
  · exact whitePair_twoArm_layouts_le 5 (by decide) spectator deleted hs hd
  · exact whitePair_oneArm_layouts_le 6 (by decide) spectator deleted hs hd
  · exact whitePair_oneArm_layouts_le 7 (by decide) spectator deleted hs hd

/-- The two-point bound on the original arithmetic for every valid
outer flag list. The choice of a binary mask introduces no restriction. -/
theorem whitePair_all_prices_le (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2) (hCount : flags.count 1 ≤ 1) :
    ∃ cost, generationLocalPrice c 1 flags = some cost ∧ cost ≤ 5504268740474 := by
  obtain ⟨spectator, deleted, hs, hd, he⟩ := whitePair_has_encoded_layout c flags hLen hFlags hCount
  obtain ⟨cost, hp, hc⟩ := whitePair_all_layouts_le c spectator deleted hs hd
  exact ⟨cost, he.symm.trans hp, hc⟩

/-- The maximum of the finite two-point arithmetic, in units of
(10^{-13}), equals the integer reported by the numerical certificate. -/
theorem whitePair_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (flags : List ℕ),
      flags.length = (generationOuterPositions c).length ∧
      (∀ f ∈ flags, f ≤ 2) ∧ flags.count 1 ≤ 1 ∧
      generationLocalPrice c 1 flags = some cost} 5504268740474 := by
  constructor
  · refine ⟨0, [0, 0, 1, 0, 0, 0, 0], by decide, ?_, by decide, ?_⟩
    · intro f hf
      simp at hf
      omega
    · change generationWhitePairPrice 0 2 0 = some 5504268740474
      exact threeArmWhitePair_attains
  · intro cost h
    obtain ⟨c, flags, hLen, hFlags, hCount, hPrice⟩ := h
    obtain ⟨b, hb, hBound⟩ := whitePair_all_prices_le c flags hLen hFlags hCount
    exact (Option.some.inj (hPrice.symm.trans hb)).trans_le hBound

end PEPSProofs.CheckerboardWhiteGeneration
