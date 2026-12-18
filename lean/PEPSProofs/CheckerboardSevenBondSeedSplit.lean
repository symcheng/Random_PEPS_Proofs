import PEPSProofs.CheckerboardSevenBondSeedFace
import PEPSProofs.CheckerboardDirectReport

/-! Split a sharp ratio under every exterior weight. An intermediate cut may contain measured sites. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open MeasureTheory
open scoped Classical ENNReal
open TNLean.PEPS (IncidentEdge TorusVertex torusGraph)
set_option maxRecDepth 4096

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj]
local notation "Sample" => gaussianGraphSamples G 7 2
local notation "μ" => gaussianGraphLaw G 7 2

theorem sharp_ratio_mul (h : V → Option (Fin 2)) (U M T : Finset V) :
    ∀ᵐ z ∂μ, deletionForwardRatio 0 h U T z =
      deletionForwardRatio 0 h U M z * deletionForwardRatio 0 h M T z := by
  filter_upwards [CheckerboardDirect.sharp_pos (G := G) (by decide : 7 ≠ 0)] with z hz
  unfold deletionForwardRatio deletionContraction
  rw [← ENNReal.ofReal_mul (div_nonneg (hz h M).le (hz h U).le)]
  congr 1
  field_simp [(hz h M).ne']

def sharpPower (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → Option (Fin 2)) (U M : Finset V)
    (z : gaussianGraphSamples G 7 2) := deletionForwardRatio 0 h U M z ^ (8 / 3 : ℝ)

theorem sharpPower_measurable (h : V → Option (Fin 2)) (U M : Finset V) :
    Measurable (sharpPower G h U M) := by
  exact (deletionForwardRatio_measurable _ _ _ _).pow_const _

theorem sharpPower_exterior (h : V → Option (Fin 2)) {M T C : Finset V}
    (hm : Disjoint M C) (ht : Disjoint T C) :
    deletionExteriorWeight 7 C (sharpPower G h M T) := by
  intro x y he
  exact congrArg (· ^ (8 / 3 : ℝ))
    (deletionForwardRatio_outside 0 h M T C hm ht x y he)

theorem sharpPower_split (h : V → Option (Fin 2)) (U M T : Finset V) (E : Sample → ℝ≥0∞) :
    (fun z ↦ E z * sharpPower G h U T z) =ᵐ[μ]
      fun z ↦ E z * sharpPower G h M T z * sharpPower G h U M z := by
  filter_upwards [sharp_ratio_mul (G := G) h U M T] with z hz
  unfold sharpPower
  rw [hz, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  ac_rfl

theorem sharp_cut_append {C R U M T : Finset V} {h : V → Option (Fin 2)}
    {A Z : ℝ≥0∞} (hc : C ⊆ R) (hm : Disjoint M C) (ht : Disjoint T C)
    (ha : ReadoutCutRatioMoment (G := G) (D := 7) C 0 h U M (8 / 3) A)
    (hz : ReadoutCutRatioMoment (G := G) (D := 7) (R \ C) 0 h M T (8 / 3) Z) :
    ReadoutCutRatioMoment (G := G) (D := 7) R 0 h U T (8 / 3) (A * Z) := by
  refine readoutCut_bound_of_all_exterior_weights R (sharpPower G h U T)
    (sharpPower_measurable _ _ _) _ ?_
  intro E hE he
  let W (z : Sample) := E z * sharpPower G h M T z
  have hw : deletionExteriorWeight 7 C W := by
    intro x y hxy
    exact congrArg₂ (· * ·) (deletionExteriorWeight_mono hc he x y hxy)
      (sharpPower_exterior h hm ht x y hxy)
  rw [lintegral_congr_ae (sharpPower_split h U M T E), mul_assoc]
  refine (readoutCut_weighted_bound C (sharpPower G h U M) W
    (sharpPower_measurable _ _ _) (hE.mul (sharpPower_measurable _ _ _)) hw A ha).trans ?_
  exact mul_le_mul' le_rfl (readoutCut_weighted_bound (R \ C) (sharpPower G h M T) E
    (sharpPower_measurable _ _ _) hE (deletionExteriorWeight_mono Finset.sdiff_subset he) Z hz)

/-- Both denominators start after deleting C. Only tensors of R outside C are integrated. -/
def afterSeed (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (y : H → Fin 2)
    (B C R : Finset V) (A Z : ℝ≥0∞) : Prop :=
  ReadoutCutRatioMoment (G := G) (D := 7) (R \ C) 0 (history H y)
    (B ∩ (Finset.univ \ C)) (B ∩ (Finset.univ \ R)) (8 / 3) A ∧
  ReadoutCutRatioMoment (G := G) (D := 7) (R \ C) 0 (fun _ ↦ none)
    (Finset.univ \ C) (Finset.univ \ R) (8 / 3) Z

theorem append_seed {H B C R : Finset V} {y : H → Fin 2} {A Z a z : ℝ≥0∞} (hc : C ⊆ R)
    (hseed : CutPair G H y B C a z) (hrest : afterSeed G H y B C R A Z) :
    CutPair G H y B R (a * A) (z * Z) := by
  have hr : Disjoint (Finset.univ \ R) C := Finset.sdiff_disjoint.mono_right hc
  exact ⟨sharp_cut_append hc (Finset.sdiff_disjoint.mono_left Finset.inter_subset_right)
    (hr.mono_left Finset.inter_subset_right) hseed.1 hrest.1,
    sharp_cut_append hc Finset.sdiff_disjoint hr hseed.2 hrest.2⟩

theorem afterSeed_empty (H : Finset V) (y : H → Fin 2) (B C : Finset V) :
    afterSeed G H y B C C 1 1 := by
  have h (U : Finset V) (g : V → Option (Fin 2)) :
      ReadoutCutRatioMoment (G := G) (D := 7) (C \ C) 0 g U U (8 / 3) 1 := by
    refine ae_of_all _ fun w ↦ ?_
    refine le_trans (b := ∫⁻ _ : ReadoutCutInside G 7 (C \ C), (1 : ℝ≥0∞)
      ∂readoutCutInsideLaw G 7 (C \ C)) (lintegral_mono fun x ↦ ?_) ?_
    · apply ENNReal.rpow_le_one _ (by norm_num : (0 : ℝ) ≤ 8 / 3)
      unfold deletionForwardRatio
      exact ENNReal.ofReal_le_one.mpr (div_self_le_one _)
    simp
  exact ⟨h _ _, h _ _⟩

end PEPSProofs.ReadoutBorn.CheckerboardSeven
