import PEPSProofs.CheckerboardSevenBondSeedSplit
import PEPSProofs.CheckerboardSevenGaussianMoments

/-! The six singleton cases with no incoming direction on their original Gaussian cuts. -/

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

def singleBlock (dark : Bool) (i : Fin 3) : CheckerboardSevenBlock :=
  if dark then .inl i else .inr (.inl i)

def singleCost (dark : Bool) (i : Fin 3) : ℝ≥0∞ :=
  ENNReal.ofReal (checkerboardSevenInverseEndpoint (singleBlock dark i) 0 : ℝ)

theorem singleCost_order : ∀ i, 1 ≤ singleCost false i ∧ singleCost false i ≤ singleCost true i := by
  intro i
  unfold singleCost
  rw [ENNReal.one_le_ofReal]
  have h : ∀ i, 1 ≤ checkerboardSevenInverseEndpoint (singleBlock false i) 0 ∧
      checkerboardSevenInverseEndpoint (singleBlock false i) 0 ≤
        checkerboardSevenInverseEndpoint (singleBlock true i) 0 := by decide +kernel
  exact ⟨by exact_mod_cast (h i).1, ENNReal.ofReal_le_ofReal (by exact_mod_cast (h i).2)⟩

theorem singleCost_gamma (dark : Bool) (i : Fin 3) :
    bornGammaMeanMoment (singleBlock dark i).rows (-(8 / 3 : ℝ)) ≤ singleCost dark i := by
  have hn : (8 / 3 : ℝ) < (singleBlock dark i).rows := by
    have h : ∀ c i, 3 ≤ (singleBlock c i).rows := by decide
    have h' : (3 : ℝ) ≤ (singleBlock dark i).rows := by exact_mod_cast h dark i
    linarith
  have hp : 0 < (singleBlock dark i).rows := by
    exact_mod_cast (show (0 : ℝ) < (singleBlock dark i).rows by linarith)
  have h := checkerboardSeven_gaussianSingleton_noGifts_endpoint (singleBlock dark i)
    (by cases dark <;> rfl)
  rw [gaussianColumnMean_rpow_lintegral_eq_gamma hp (by linarith)] at h
  exact h

omit [Fintype V] in
theorem single_shape (H : Finset V) (y : H → Fin 2) (v : V) (i : Fin 3) :
    bornClosedSiteShape (7 ^ (i.val + 2)) (bornSiteProfile H y v) =
      (singleBlock (decide (v ∈ H)) i).rows := by
  by_cases h : v ∈ H <;>
    simp [bornClosedSiteShape, bornSiteProfile, h, singleBlock, CheckerboardSevenBlock.rows,
      CheckerboardSevenBlock.firstEarlier, CheckerboardSevenBlock.blackCount]

theorem single_factor (H : Finset V) (y : H → Fin 2) (B U : Finset V) (v : V) (hv : v ∉ U)
    (F : Finset (IncidentEdge G v)) (hc : BornCommonClosed v U F) (i : Fin 3)
    (hi : F.card = i.val + 2) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G 7 2 v,
      (∫⁻ z, CheckerboardDirect.factor H y B (insert v U) U (8 / 3)
        ((gaussianGraphSplit G 7 2 v).symm (r, z)) ∂gaussianGraphSiteLaw G 7 2 v) ≤
        singleCost (decide (v ∈ H)) i := by
  have hn : (8 / 3 : ℝ) < bornClosedSiteShape (7 ^ F.card) (bornSiteProfile H y v) := by
    rw [hi, single_shape]
    have h : ∀ c i, 3 ≤ (singleBlock c i).rows := by decide
    exact lt_of_lt_of_le (by norm_num : (8 / 3 : ℝ) < 3) (by exact_mod_cast h _ i)
  have h := CheckerboardDirect.factor_moment (by decide : 7 ≠ 0) (by decide) H y B U v hv F hc
    (8 / 3) (Or.inl (by norm_num)) (fun _ ↦ hn)
  filter_upwards [h] with r hr
  refine hr.trans ?_
  split
  · rw [hi, single_shape]
    exact singleCost_gamma _ _
  cases decide (v ∈ H)
  · exact (singleCost_order i).1
  exact (singleCost_order i).1.trans (singleCost_order i).2

theorem sharpPower_factor (H : Finset V) (y : H → Fin 2) (B U T : Finset V) (z : Sample) :
    sharpPower G (history H y) (B ∩ U) (B ∩ T) z =
      CheckerboardDirect.factor H y B U T (8 / 3) z := by
  have h := div_nonneg
    (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) (B ∩ T))
    (partialContraction_nonneg (bornDefectRows (gaussianGraphRows z) H y) (B ∩ U))
  rw [sharpPower, CheckerboardDirect.factor_eq, deletionForwardRatio, deletionContraction,
    deletionContraction, contraction_sharp_eq_bornDefect, contraction_sharp_eq_bornDefect,
    ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.rpow_neg_eq_inv_rpow, inv_div]

theorem single_cut (H : Finset V) (y : H → Fin 2) (B T : Finset V) {v : V}
    (hv : v ∉ T) {i : Fin 3} (hi : supportDegree G T v = i.val + 2) :
    ReadoutCutRatioMoment (G := G) (D := 7) {v} 0 (history H y)
      (B ∩ (Finset.univ \ T)) (B ∩ (Finset.univ \ insert v T)) (8 / 3)
      (singleCost (decide (v ∈ H)) i) := by
  let U := Finset.univ \ insert v T
  obtain ⟨F, hF, hc⟩ := readoutEight_earlierLegs (G := G) T v
  have hf : F.card = i.val + 2 := hF.trans ((CheckerboardPlan.degree_contacts T v).symm.trans hi)
  have hb : BornCommonClosed v U F := by
    intro e he
    obtain ⟨w, hn, hw, hw'⟩ := hc e he
    exact ⟨w, hn, fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hw), hw'⟩
  have heq : Finset.univ \ T = insert v U := by
    ext w
    by_cases hw : w = v <;> simp [hw, U, hv]
  rw [heq]
  refine readoutCut_bound_of_all_exterior_weights {v} (sharpPower G (history H y) _ _)
    (sharpPower_measurable _ _ _) _ ?_
  intro E hE he
  simp_rw [sharpPower_factor]
  refine gaussianGraph_weightedFresh_lintegral_le v _ E
    (bornTiltDeletionWeight_measurable _ _ _ _ _ _ _ _ _) hE _ ?_
    (single_factor H y B U v (by simp [U]) F hb i hf)
  intro r a
  apply he
  intro w hw
  have hne : w ≠ v := by simpa using hw
  exact (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G 7 2) v (r, a) ⟨w, hne⟩).trans
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G 7 2) v (r, 0) ⟨w, hne⟩).symm

theorem single_trace (T : Finset V) {v : V} (hv : v ∉ T) {i : Fin 3}
    (hi : supportDegree G T v = i.val + 2) :
    ReadoutCutRatioMoment (G := G) (D := 7) {v} 0 (fun _ ↦ none)
      (Finset.univ \ T) (Finset.univ \ insert v T) (8 / 3) (singleCost false i) := by
  have hh : history (∅ : Finset V) (fun _ ↦ 0) = fun _ ↦ none := by
    funext w
    simp [history]
  simpa only [hh, Finset.univ_inter, Finset.notMem_empty, decide_false] using
    single_cut ∅ (fun _ ↦ 0) Finset.univ T hv hi

end PEPSProofs.ReadoutBorn.CheckerboardSeven
