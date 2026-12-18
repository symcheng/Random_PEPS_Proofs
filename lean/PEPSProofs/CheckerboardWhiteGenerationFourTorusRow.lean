import PEPSProofs.CheckerboardWhiteGenerationFourTheorem
import PEPSProofs.CheckerboardWhiteGenerationFourTorus

/-! Apply the exact fourth-row numerical bound to a four-point torus selection. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- A four-white torus selection with non-detached active cuts has an
endpoint whose exact local numerical price satisfies the fourth-row bound.
The flag data records which outer sites are selected or deleted. -/
theorem whiteFour_torus_price_le {L : ℕ} (hL : 12 < L) (pts : Finset (ZMod L × ZMod L))
    (hCard : pts.card = 4) (cut : ZMod L × ZMod L → Fin 8) (flags : ZMod L × ZMod L → List ℕ)
    (hLength : ∀ a ∈ pts, (flags a).length = (generationOuterPositions (cut a)).length)
    (hFlags : ∀ a ∈ pts, ∀ f ∈ flags a, f ≤ 2)
    (hSelected : ∀ a ∈ pts, ∀ pf ∈ (generationOuterPositions (cut a)).zip (flags a),
      pf.2 = 1 ↔ torusOffset a pf.1 ∈ pts) :
    ∃ a ∈ pts, ∃ cost, generationLocalPrice (cut a) 3 (flags a) = some cost ∧ cost ≤ 9719839789916 := by
  obtain ⟨a,ha,hMask⟩ := whiteFour_choose_torus_anchor hL pts hCard
  exact ⟨a,ha,whiteFour_price_le (cut a) _ (flags a) hMask (hLength a ha) (hFlags a ha)
    (whiteFour_flags_project pts a (cut a) (flags a) (hLength a ha) (hSelected a ha))⟩

end PEPSProofs.CheckerboardWhiteGeneration
