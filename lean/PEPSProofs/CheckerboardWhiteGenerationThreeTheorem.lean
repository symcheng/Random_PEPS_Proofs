import PEPSProofs.CheckerboardWhiteGenerationPairTheorem
import PEPSProofs.CheckerboardWhiteGenerationThreeGeometry
import PEPSProofs.CheckerboardWhiteGenerationThreeSector

/-! Exact finite arithmetic for the third white generation row. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- Both branches of the third row use the same exact maximum over
the finite, anchored local-price problem. -/
theorem whiteTriple_all_prices_le (c : Fin 8) (flags : List ℕ)
    (hLen : flags.length = (generationOuterPositions c).length)
    (hFlags : ∀ f ∈ flags, f ≤ 2)
    (hAnchor : flags.count 1 ≤ 1 ∨
      (flags.count 1 = 2 ∧ ∃ i j, generationWhiteTriangleSector c i j = true ∧
        flags.map (· == 1) = whiteTriangleSelection (generationOuterPositions c).length i j)) :
    ∃ cost, generationLocalPrice c 2 flags = some cost ∧ cost ≤ 5530288815632 := by
  rcases hAnchor with hCount | ⟨hCount, i, j, hSector, hVisible⟩
  · obtain ⟨x, hx, hBound⟩ := whitePair_all_prices_le c flags hLen hFlags hCount
    obtain ⟨y, hy, hMono⟩ := generationLocalPrice_moreOld_le c flags (old₂ := 2) (by decide) (by decide) hx
    exact ⟨y, hy, hMono.trans (hBound.trans (by decide))⟩
  · exact whiteTriangle_all_prices_le c i j flags hSector hFlags hCount hVisible

/-- The finite third-row maximum (in units of (10^{-13})) is attained
in the three-arm cut with one axial and one diagonal spectator. -/
theorem whiteTriple_price_hasGreatest :
    IsGreatest {cost : ℕ | ∃ (c : Fin 8) (flags : List ℕ),
      flags.length = (generationOuterPositions c).length ∧ (∀ f ∈ flags, f ≤ 2) ∧
      (flags.count 1 ≤ 1 ∨ (flags.count 1 = 2 ∧
        ∃ i j, generationWhiteTriangleSector c i j = true ∧
        flags.map (· == 1) = whiteTriangleSelection (generationOuterPositions c).length i j)) ∧
      generationLocalPrice c 2 flags = some cost} 5530288815632 := by
  constructor
  · refine ⟨0, [1,0,1,0,0,0,0], by decide, ?_, Or.inr ⟨by decide, 0, 2, whiteTriangle_attains.1, by decide⟩,
      whiteTriangle_attains.2⟩
    intro f hf
    simp at hf
    omega
  · intro cost h
    obtain ⟨c, flags, hLen, hFlags, hAnchor, hPrice⟩ := h
    obtain ⟨b, hb, hBound⟩ := whiteTriple_all_prices_le c flags hLen hFlags hAnchor
    exact (Option.some.inj (hPrice.symm.trans hb)).trans_le hBound

end PEPSProofs.CheckerboardWhiteGeneration
