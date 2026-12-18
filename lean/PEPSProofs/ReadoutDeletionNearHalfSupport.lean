import PEPSProofs.ReadoutDeletionNearHalfHolder
import PEPSProofs.ReadoutDeletionNearHalfCut
import PEPSProofs.ReadoutDeletionNearHalfRatios
import PEPSProofs.ReadoutDeletionNeighborhoodOrder

/-! Conditional Hölder on the nonleaf core, then Cauchy–Schwarz on
the leaves, with the true exterior history weight. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- One conditional ratio cost at a prescribed exponent on a fixed
set of refreshed tensors. -/
def ReadoutCutRatioMoment (C : Finset V) (q : ℝ) (h : V → Option (Fin 2))
    (U T : Finset V) (p : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ᵐ y ∂readoutCutOutsideLaw G D C,
    (∫⁻ x, deletionForwardRatio q h U T ((readoutCutIso G D C).symm (x, y)) ^ p
      ∂readoutCutInsideLaw G D C) ≤ K

/-- The core and leaf cost inputs for the direct four-moment argument.
The ball ratios retain the history effects outside the support's closed
neighborhood. -/
structure ReadoutNearHalfCosts (q : ℝ) (h : V → Option (Fin 2))
    (B S C : Finset V) where
  fullCoreCost : ℝ≥0∞
  ballCoreCost : ℝ≥0∞
  fullLeafCost : ℝ≥0∞
  ballLeafCost : ℝ≥0∞
  fullCore : ReadoutCutRatioMoment (G := G) (D := D) C q (fun _ ↦ none)
    Finset.univ (Finset.univ \ C) (8 / 3) fullCoreCost
  ballCore : ReadoutCutRatioMoment (G := G) (D := D) C q (traceReadoutOn (closedSupportNeighborhood G S) h)
    B (B \ C) (8 / 3) ballCoreCost
  fullLeaf : ReadoutCutRatioMoment (G := G) (D := D) (closedSupportNeighborhood G S \ C) q (fun _ ↦ none)
    (Finset.univ \ C) (componentExterior G S) 2 fullLeafCost
  ballLeaf : ReadoutCutRatioMoment (G := G) (D := D) (closedSupportNeighborhood G S \ C) q
    (traceReadoutOn (closedSupportNeighborhood G S) h) (B \ C) (B ∩ componentExterior G S) 2 ballLeafCost

def ReadoutNearHalfCosts.combined {q : ℝ} {h : V → Option (Fin 2)} {B S C : Finset V}
    (cost : ReadoutNearHalfCosts (G := G) (D := D) q h B S C) : ℝ≥0∞ :=
  (cost.fullCoreCost ^ (3 / 8 : ℝ) * cost.ballCoreCost ^ (3 / 8 : ℝ)) *
    (cost.fullLeafCost ^ (1 / 2 : ℝ) * cost.ballLeafCost ^ (1 / 2 : ℝ))

set_option maxHeartbeats 1700000 in
/-- An actual resummed support contribution bounded by the fourth
moment and the traced denominator costs in the direct Born proof. -/
theorem nearHalf_sharpExteriorContribution_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1 / 2)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (B S C : Finset V)
    (v : V) (a : Fin 2) (hv : v ∈ S) (hFresh : h v = none)
    (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    (cost : ReadoutNearHalfCosts (G := G) (D := D) q h B S C) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionSharpActivity q h B S v a x ^ (4 : ℕ) ∂gaussianGraphLaw G D 2) ≤ A) :
    (∫⁻ x, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a)
      ∂gaussianGraphLaw G D 2) ≤
      (ENNReal.ofReal (((2 * q) ^ ((closedSupportNeighborhood G S) ∩ B).card)⁻¹) *
        (A ^ (1 / 4 : ℝ) * cost.combined)) *
        ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G D 2 := by
  let μ := gaussianGraphLaw G D 2
  let W := closedSupportNeighborhood G S
  let E := componentExterior G S
  let L := W \ C
  let h' := traceReadoutOn W h
  let T := deletionSharpActivity (G := G) (D := D) q h B S v a
  let wt := deletionExteriorHistoryDensity (G := G) (D := D) q h S
  let aC := deletionForwardRatio (G := G) (D := D) q (fun _ ↦ none) Finset.univ (Finset.univ \ C)
  let bC := deletionForwardRatio (G := G) (D := D) q h' B (B \ C)
  let aL := deletionForwardRatio (G := G) (D := D) q (fun _ ↦ none) (Finset.univ \ C) E
  let bL := deletionForwardRatio (G := G) (D := D) q h' (B \ C) (B ∩ E)
  let keep : ℝ≥0∞ := ENNReal.ofReal (((2 * q) ^ (W ∩ B).card)⁻¹)
  have hq₂ : q < 1 := by linarith
  have hWE : W = Eᶜ := (componentExterior_compl_eq_closedSupport (G := G) S).symm
  have hDisj : Disjoint W E := by
    rw [hWE]
    exact Finset.disjoint_left.mpr fun v hv hE ↦ (Finset.mem_compl.mp hv) hE
  have hDisjC : Disjoint E C := hDisj.symm.mono_right hCW
  have hDisjB : Disjoint (B ∩ E) W := hDisj.symm.mono_left Finset.inter_subset_right
  have hWtM : Measurable wt := deletionExteriorHistoryDensity_measurable _ _ _
  have hTM : Measurable T := deletionSharpActivity_measurable _ _ _ _ _ _
  have haCM : Measurable aC := deletionForwardRatio_measurable _ _ _ _
  have hbCM : Measurable bC := deletionForwardRatio_measurable _ _ _ _
  have haLM : Measurable aL := deletionForwardRatio_measurable _ _ _ _
  have hbLM : Measurable bL := deletionForwardRatio_measurable _ _ _ _
  have hFirst := deletionSharpContribution_eq_ae (G := G) hq hq₂ hD h B S v a
  have hcomp := deletionForwardRatio_traceReadoutOn_le_ae (G := G) hq hq₁.le hD h B (B ∩ E) W hDisjB
  have hSplitA := deletionForwardRatio_mul_ae (G := G) hq hq₂ hD (fun _ ↦ none) Finset.univ (Finset.univ \ C) E
  have hSplitB := deletionForwardRatio_mul_ae (G := G) hq hq₂ hD h' B (B \ C) (B ∩ E)
  have hPoint :
      ∀ᵐ x ∂μ, ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a) ≤
        keep * ((wt x * (aL x * bL x)) * (T x * (aC x * bC x))) := by
    filter_upwards [hFirst, hcomp, hSplitA, hSplitB] with x hx hc ha hb
    rw [hx, ha]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc zero_le) zero_le) zero_le).trans_eq ?_
    change wt x * (T x * ((aC x * aL x) *
      (keep * deletionForwardRatio q h' B (B ∩ E) x))) = _
    rw [hb]
    change wt x * (T x * ((aC x * aL x) * (keep * (bC x * bL x)))) =
      keep * ((wt x * (aL x * bL x)) * (T x * (aC x * bC x)))
    ac_rfl
  let Mcore := A ^ (1 / 4 : ℝ) * (cost.fullCoreCost ^ (3 / 8 : ℝ) * cost.ballCoreCost ^ (3 / 8 : ℝ))
  let Mleaf := cost.fullLeafCost ^ (1 / 2 : ℝ) * cost.ballLeafCost ^ (1 / 2 : ℝ)
  have hTinside (x y : gaussianGraphSamples G D 2) (hxy : ∀ w ∈ C, x w = y w) :
      T x ^ (4 : ℕ) = T y ^ (4 : ℕ) := by
    simp only [T, deletionSharpActivity,
      sharpRootActivity_agree hq₁ h B S v a hv hFresh (fun w hw ↦ hxy w (hSC hw))]
  have hCore : ∀ᵐ y ∂readoutCutOutsideLaw G D C,
      (∫⁻ x, (fun z ↦ T z * (aC z * bC z)) ((readoutCutIso G D C).symm (x, y))
        ∂readoutCutInsideLaw G D C) ≤ Mcore := by
    filter_upwards [cost.fullCore, cost.ballCore] with y ha hb
    let e := readoutCutIso G D C
    let e' (x : ReadoutCutInside G D C) := e.symm (x, y)
    have he : Measurable e' := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hHolder := readout_nearHalf_coreHolder (readoutCutInsideLaw G D C)
      (T ∘ e') (aC ∘ e') (bC ∘ e') (hTM.comp he) (haCM.comp he) (hbCM.comp he)
    have hA : (∫⁻ x, (T ∘ e') x ^ (4 : ℕ) ∂readoutCutInsideLaw G D C) ≤ A := by
      exact (readoutCut_inside_integral_eq C (fun x ↦ T x ^ (4 : ℕ)) (hTM.pow_const _) hTinside y).trans_le hAct
    exact hHolder.trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
      (mul_le_mul' (ENNReal.rpow_le_rpow ha (by norm_num : 0 ≤ (3 / 8 : ℝ)))
        (ENNReal.rpow_le_rpow hb (by norm_num : 0 ≤ (3 / 8 : ℝ)))))
  have hLeaf : ∀ᵐ y ∂readoutCutOutsideLaw G D L,
      (∫⁻ x, (fun z ↦ aL z * bL z) ((readoutCutIso G D L).symm (x, y))
        ∂readoutCutInsideLaw G D L) ≤ Mleaf := by
    filter_upwards [cost.fullLeaf, cost.ballLeaf] with y ha hb
    let e := readoutCutIso G D L
    let e' (x : ReadoutCutInside G D L) := e.symm (x, y)
    have he : Measurable e' := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hHolder := readout_nearHalf_leafHolder (readoutCutInsideLaw G D L)
      (aL ∘ e') (bL ∘ e') (haLM.comp he) (hbLM.comp he)
    have hPow (u : ℝ≥0∞) : u ^ (2 : ℝ) = u ^ (2 : ℕ) := by simp
    simp only [hPow] at ha hb
    exact hHolder.trans (mul_le_mul' (ENNReal.rpow_le_rpow ha (by norm_num : 0 ≤ (1 / 2 : ℝ)))
      (ENNReal.rpow_le_rpow hb (by norm_num : 0 ≤ (1 / 2 : ℝ))))
  have hWtOutsideC := deletionExteriorHistoryDensity_outside (G := G) (D := D) q h S C hDisjC.symm
  have hWtOutsideL := deletionExteriorHistoryDensity_outside (G := G) (D := D) q h S L
    (hDisj.mono_left Finset.sdiff_subset)
  have haLout := deletionForwardRatio_outside (G := G) (D := D) q (fun _ ↦ none) (Finset.univ \ C) E C
    Finset.sdiff_disjoint hDisjC
  have hbLout := deletionForwardRatio_outside (G := G) (D := D) q h' (B \ C) (B ∩ E) C
    Finset.sdiff_disjoint (hDisjC.mono_left Finset.inter_subset_right)
  have hg : deletionExteriorWeight D C (fun x ↦ wt x * (aL x * bL x)) := by
    intro x y hxy
    exact congrArg₂ (· * ·) (hWtOutsideC x y hxy)
      (congrArg₂ (· * ·) (haLout x y hxy) (hbLout x y hxy))
  have hCoreBound := readoutCut_weighted_bound C (fun x ↦ T x * (aC x * bC x))
    (fun x ↦ wt x * (aL x * bL x)) (hTM.mul (haCM.mul hbCM)) (hWtM.mul (haLM.mul hbLM))
    hg Mcore hCore
  have hLeafBound := readoutCut_weighted_bound L (fun x ↦ aL x * bL x) wt (haLM.mul hbLM) hWtM
    hWtOutsideL Mleaf hLeaf
  calc
    _ ≤ ∫⁻ x, keep * ((wt x * (aL x * bL x)) * (T x * (aC x * bC x))) ∂μ := lintegral_mono_ae hPoint
    _ = keep * ∫⁻ x, (wt x * (aL x * bL x)) * (T x * (aC x * bC x)) ∂μ :=
      lintegral_const_mul keep ((hWtM.mul (haLM.mul hbLM)).mul (hTM.mul (haCM.mul hbCM)))
    _ ≤ keep * (Mcore * (Mleaf * ∫⁻ x, wt x ∂μ)) :=
      mul_le_mul_of_nonneg_left (hCoreBound.trans (mul_le_mul_of_nonneg_left hLeafBound zero_le)) zero_le
    _ = _ := by
      change keep * (Mcore * (Mleaf * ∫⁻ x, wt x ∂μ)) =
        (keep * (A ^ (1 / 4 : ℝ) * cost.combined)) * ∫⁻ x, wt x ∂μ
      simp only [Mcore, Mleaf, ReadoutNearHalfCosts.combined]
      ac_rfl

end PEPSProofs.ReadoutBorn
