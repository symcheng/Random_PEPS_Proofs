import PEPSProofs.CheckerboardEightContact
import PEPSProofs.CheckerboardNineSquare
import PEPSProofs.ReadoutDeletionNearHalfCutDuality
import PEPSProofs.CheckerboardDeletionIdentity

/-! The initial square on the approximation ball. Only one corner needs to be inactive. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

open CheckerboardNine (Fourth)

def contactCost : ℝ≥0∞ := ENNReal.ofReal (inverseFourth 7)

theorem seed_contact (H : Finset V) (y : H → Fin 2) (B : Finset V)
    {R : Finset V} {v w : V} (hv : v ∉ R) (hw : w ∈ R) (ha : G.Adj v w) :
    Fourth G 7 H y B R (insert v R) contactCost := by
  obtain ⟨F, hF, hc⟩ := readoutEightClosedLegs_adj R hw ha
  refine CheckerboardEight.fourth_closed (by decide) H y B v hv F hc (by decide : 4 < 7) ?_
  rw [hF, pow_one]
  split <;> decide

theorem seed_ball_fourth (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (P : ReadoutEightPlaquette G) (hB : P.a ∉ B) :
    Fourth G 7 H y B ∅ P.sites (contactCost ^ 3) := by
  obtain ⟨hb, hc, hd, hs⟩ := CheckerboardNine.square_order P
  have h₁ := CheckerboardNine.fourth_inactive (G := G) (by decide : 7 ≠ 0) H y B P.a hB
  have h₂ := seed_contact H y B hb (Finset.mem_singleton_self _) P.ab.symm
  have h₃ := seed_contact H y B hc (Finset.mem_insert_self _ _) P.bc.symm
  have h₄ := seed_contact H y B hd (Finset.mem_insert_self _ _) P.cd.symm
  have hx := Fourth.append (by decide) (Finset.empty_subset _) (Finset.subset_insert _ _) h₁ h₂
  have hy := Fourth.append (by decide) (Finset.empty_subset _) (Finset.subset_insert _ _) hx h₃
  rw [hs, pow_succ, sq]
  simpa only [one_mul] using
    Fourth.append (by decide) (Finset.empty_subset _) (Finset.subset_insert _ _) hy h₄

theorem ratio_fourth (H : Finset V) (y : H → Fin 2) (B C : Finset V)
    (z : gaussianGraphSamples G 7 2) :
    deletionForwardRatio 0 (history H y) B (B ∩ (Finset.univ \ C)) z ^ (4 : ℝ) =
      CheckerboardDirect.factor H y B (Finset.univ \ ∅) (Finset.univ \ C) 4 z := by
  have h := div_nonneg
    (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) (B ∩ (Finset.univ \ C)))
    (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) B)
  rw [CheckerboardDirect.factor_eq, deletionForwardRatio, deletionContraction,
    deletionContraction, contraction_sharp_eq_bornDefect, contraction_sharp_eq_bornDefect,
    Finset.sdiff_empty, Finset.inter_univ, ENNReal.ofReal_rpow_of_nonneg h (by norm_num),
    Real.rpow_neg_eq_inv_rpow, inv_div]

theorem seed_power_bound (t : ℝ≥0∞) :
    t ^ (8 / 3 : ℝ) ≤ 1 + t ^ (4 : ℝ) := by
  rcases le_total t 1 with h | h
  · exact (ENNReal.rpow_le_one h (by norm_num)).trans (le_add_right le_rfl)
  exact (ENNReal.rpow_le_rpow_of_exponent_le h (by norm_num : (8 / 3 : ℝ) ≤ 4)).trans
    (le_add_left le_rfl)

theorem seed_ball_moment (H : Finset V) (y : H → Fin 2) (B : Finset V)
    (P : ReadoutEightPlaquette G) (hB : P.a ∉ B) :
    ReadoutCutRatioMoment (G := G) (D := 7) P.sites 0 (history H y)
      B (B ∩ (Finset.univ \ P.sites)) (8 / 3) (1 + contactCost ^ 3) := by
  let f := deletionForwardRatio (G := G) (D := 7) 0 (history H y) B (B ∩ (Finset.univ \ P.sites))
  refine readoutCut_bound_of_all_exterior_weights P.sites (fun z ↦ f z ^ (8 / 3 : ℝ))
    ((deletionForwardRatio_measurable _ _ _ _).pow_const _) _ ?_
  intro E hE he
  have h := seed_ball_fourth H y B P hB E hE (by simpa using he)
  rw [add_mul, one_mul]
  let g := CheckerboardDirect.factor (G := G) (D := 7) H y B
    (Finset.univ \ ∅) (Finset.univ \ P.sites) 4
  refine le_trans (b := ∫⁻ z, E z + E z * g z ∂gaussianGraphLaw G 7 2)
    (lintegral_mono fun z ↦ (mul_le_mul' (le_refl (E z)) (seed_power_bound (f z))).trans_eq ?_) ?_
  · rw [mul_add, mul_one, ratio_fourth]
  rw [lintegral_add_left hE]
  exact add_le_add le_rfl h

end PEPSProofs.ReadoutBorn.CheckerboardSeven
