import PEPSProofs.CheckerboardWhiteGenerationMidOrientations
import PEPSProofs.CheckerboardWhiteGenerationMidTheorem
import PEPSProofs.CheckerboardWhiteGenerationFourTorusRow

/-! Apply the half-plane white-row certificate to the paper's medium-size
torus selections. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

/-- With five to 21 selected white torus sites and active cuts, some
endpoint obeys the exact half-plane row of the local price certificate. -/
theorem whiteMid_torus_price_le {L : ℕ} (hL : 84 < L) (pts : Finset (ZMod L × ZMod L))
    (hLow : 5 ≤ pts.card) (hHigh : pts.card ≤ 21) (cut : ZMod L × ZMod L → Fin 8)
    (flags : ZMod L × ZMod L → List ℕ)
    (hLength : ∀ a ∈ pts, (flags a).length = (generationOuterPositions (cut a)).length)
    (hFlags : ∀ a ∈ pts, ∀ f ∈ flags a, f ≤ 2)
    (hSelected : ∀ a ∈ pts, ∀ pf ∈ (generationOuterPositions (cut a)).zip (flags a),
      pf.2 = 1 ↔ torusOffset a pf.1 ∈ pts) :
    ∃ a ∈ pts, ∃ cost, generationLocalPrice (cut a) (pts.card-1) (flags a) = some cost ∧
      cost ≤ 9973808608969 := by
  have hNe : pts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha,hMask⟩ := whiteMid_choose_torus_anchor hL pts hNe hHigh
  exact ⟨a,ha,whiteMid_price_le (cut a) _ (flags a) hMask (hLength a ha) (hFlags a ha)
    (whiteFour_flags_project pts a (cut a) (flags a) (hLength a ha) (hSelected a ha)) hLow⟩

/-- Reorienting the local cut by any square symmetry preserves the exact
row. Each site may use its own cut orientation. -/
theorem whiteMid_torus_oriented_price_le {L : ℕ} (hL : 84 < L) (pts : Finset (ZMod L × ZMod L))
    (hLow : 5 ≤ pts.card) (hHigh : pts.card ≤ 21) (cut : ZMod L × ZMod L → Fin 8)
    (turns : ZMod L × ZMod L → Fin 4) (reflected : ZMod L × ZMod L → Bool)
    (flags : ZMod L × ZMod L → List ℕ)
    (hLength : ∀ a ∈ pts, (flags a).length = (generationOuterPositions (cut a)).length)
    (hFlags : ∀ a ∈ pts, ∀ f ∈ flags a, f ≤ 2)
    (hSelected : ∀ a ∈ pts, (flags a).map (· == 1) = whiteFourVisible (cut a)
      (whiteMidOrientMask (turns a) (reflected a) (whiteFourTorusMaskAt pts a))) :
    ∃ a ∈ pts, ∃ cost, generationLocalPrice (cut a) (pts.card-1) (flags a) = some cost ∧
      cost ≤ 9973808608969 := by
  have hNe : pts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha,hMask⟩ := whiteMid_choose_torus_anchor hL pts hNe hHigh
  have hOriented := whiteMid_orient_mask_mem (turns a) (reflected a) _ hMask
  exact ⟨a,ha,whiteMid_price_le (cut a) _ (flags a) hOriented (hLength a ha) (hFlags a ha)
    (hSelected a ha) hLow⟩

end PEPSProofs.CheckerboardWhiteGeneration
