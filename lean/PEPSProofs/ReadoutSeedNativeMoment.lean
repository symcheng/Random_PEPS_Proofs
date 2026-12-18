import PEPSProofs.ReadoutSeedNativeBound
import PEPSProofs.ReadoutSeedPathMoment

/-! Conditional inverse fourth moment of the actual fully traced
three-site PEPS seed ratio, with the exterior held fixed. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace SeedGraphPath

abbrev FreshPathSamples (P : SeedGraphPath (G := G)) (D : ℕ) :=
  (gaussianGraphSiteSample G D 2 (P.vertex 1).val × gaussianGraphSiteSample G D 2 (P.vertex 2).val) ×
    gaussianGraphSiteSample G D 2 (P.vertex 0).val

def freshPathLaw (P : SeedGraphPath (G := G)) (D : ℕ) : Measure (P.FreshPathSamples D) :=
  ((gaussianGraphSiteLaw G D 2 (P.vertex 1).val).prod (gaussianGraphSiteLaw G D 2 (P.vertex 2).val)).prod
    (gaussianGraphSiteLaw G D 2 (P.vertex 0).val)

def patchPath {D : ℕ} (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (w : P.FreshPathSamples D) : gaussianGraphSamples G D 2 :=
  Function.update (Function.update (Function.update x (P.vertex 0).val w.2)
    (P.vertex 1).val w.1.1) (P.vertex 2).val w.1.2

private theorem patchPath_left {D : ℕ} (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (w : P.FreshPathSamples D) : P.patchPath x w (P.vertex 0).val = w.2 := by
  have hac : (P.vertex 0).val ≠ (P.vertex 2).val := P.ac_ne
  have hab : (P.vertex 0).val ≠ (P.vertex 1).val := G.ne_of_adj P.ab
  rw [patchPath, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]

private theorem patchPath_center {D : ℕ} (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (w : P.FreshPathSamples D) : P.patchPath x w (P.vertex 1).val = w.1.1 := by
  have hbc : (P.vertex 1).val ≠ (P.vertex 2).val := G.ne_of_adj P.bc
  rw [patchPath, Function.update_of_ne hbc, Function.update_self]

private theorem patchPath_right {D : ℕ} (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (w : P.FreshPathSamples D) : P.patchPath x w (P.vertex 2).val = w.1.2 := by
  rw [patchPath, Function.update_self]

private theorem exteriorAmplitude_patch {D : ℕ} (P : SeedGraphPath (G := G)) (x : gaussianGraphSamples G D 2)
    (w : P.FreshPathSamples D) (U : Finset V) :
    (seedCut (G := G) P.sites).cutAmplitude (gaussianGraphRows (P.patchPath x w)) U =
      (seedCut (G := G) P.sites).cutAmplitude (gaussianGraphRows x) U := by
  apply cutAmplitude_congr _ _ (fun _ ↦ Iff.rfl)
  intro v
  have h : v.val ≠ P.a ∧ v.val ≠ P.b ∧ v.val ≠ P.c := by
    simpa only [seedCut, Finset.mem_insert, Finset.mem_singleton, not_or] using v.property
  have hv : P.patchPath x w v.val = x v.val := by
    have ha : v.val ≠ (P.vertex 0).val := h.1
    have hb : v.val ≠ (P.vertex 1).val := h.2.1
    have hc : v.val ≠ (P.vertex 2).val := h.2.2
    rw [patchPath, Function.update_of_ne hc, Function.update_of_ne hb, Function.update_of_ne ha]
  funext s i
  simp only [gaussianGraphRows, hv]

end SeedGraphPath

def nativePathConditionalCost (D : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((64 * (D : ℝ) ^ 2) ^ 4) * bareSeedPathMoment D

theorem nativePathConditionalCost_finite {n : ℕ} (hn : 4 < n) :
    nativePathConditionalCost (n + 1) < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bareSeedPath_extended_finite hn)

private theorem seedInverseFourth_div_scale {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    seedInverseFourth (t / c) = ENNReal.ofReal (c ^ 4) * seedInverseFourth t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp only [zero_div, seedInverseFourth_zero]
    exact (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne').symm
  · rw [seedInverseFourth_eq_of_pos (div_pos h hc), seedInverseFourth_eq_of_pos h,
      ← ENNReal.ofReal_mul (pow_nonneg hc.le _), inv_div, div_eq_mul_inv, mul_pow]

set_option maxHeartbeats 2000000 in
/-- The same finite constant works for every fixed exterior with a nonzero
exterior Gram. Only the three specified site tensors are integrated here. -/
theorem seedNativePath_inverse_fourth_bound (P : SeedGraphPath (G := G)) {n : ℕ}
    (x : gaussianGraphSamples G (n + 1) 2) (U : Finset V) (hU : P.sites ⊆ U)
    (hρ : 0 < ((seedCut (G := G) P.sites).cutGram (gaussianGraphRows x) U).trace.re) :
    (∫⁻ w, seedInverseFourth
      (partialContraction (gaussianGraphRows (P.patchPath x w)) U /
        partialContraction (gaussianGraphRows (P.patchPath x w)) (U \ P.sites))
      ∂P.freshPathLaw (n + 1)) ≤ nativePathConditionalCost (n + 1) := by
  classical
  let D := n + 1
  let γ := P.freshPathLaw D
  let ψ := P.boundarySource (gaussianGraphRows x) U
  let q : ℝ := 64 * (D : ℝ) ^ 2
  have hq : 0 < q := by unfold q D; positivity
  have hψ : ‖ψ‖ = 1 := P.boundarySource_norm _ U hρ
  let f (w : (EuclideanSpace ℂ (P.CenterExterior D × SeedPathCenter D) ×
      EuclideanSpace ℂ (P.RightExterior D × SeedPathLeaf D)) ×
        EuclideanSpace ℂ (P.LeftExterior D × SeedPathLeaf D)) :=
    seedInverseFourth (‖seedTripleVector ψ.ofLp seedPathKernel w.2 w.1.1 w.1.2‖ ^ 2)
  have hf : Measurable f := seedTripleMoment_integrand_measurable ψ seedPathKernel
  have hL := seedPathLocalGaussian_measurePreserving P.sites (P.vertex 0) (P.leftLabels D)
  have hC := seedPathLocalGaussian_measurePreserving P.sites (P.vertex 1) (P.centerLabels D)
  have hR := seedPathLocalGaussian_measurePreserving P.sites (P.vertex 2) (P.rightLabels D)
  let transport (w : P.FreshPathSamples D) := ((P.centerGaussian w.1.1, P.rightGaussian w.1.2), P.leftGaussian w.2)
  have htransport : MeasurePreserving transport γ
      (((stdGaussian (EuclideanSpace ℂ (P.CenterExterior D × SeedPathCenter D))).prod
        (stdGaussian (EuclideanSpace ℂ (P.RightExterior D × SeedPathLeaf D)))).prod
          (stdGaussian (EuclideanSpace ℂ (P.LeftExterior D × SeedPathLeaf D)))) :=
    (hC.prod hR).prod hL
  have hPoint (w : P.FreshPathSamples D) :
      seedInverseFourth (partialContraction (gaussianGraphRows (P.patchPath x w)) U /
        partialContraction (gaussianGraphRows (P.patchPath x w)) (U \ P.sites)) ≤
        ENNReal.ofReal (q ^ 4) * f (transport w) := by
    let A := gaussianGraphRows (P.patchPath x w)
    let c := seedCut (G := G) P.sites
    have hAm := P.exteriorAmplitude_patch x w U
    have hGram : c.cutGram A U = c.cutGram (gaussianGraphRows x) U := by simp only [cutGram, A, c, hAm]
    have hρ' : 0 < (c.cutGram A U).trace.re := by rwa [hGram]
    have hSource : P.boundarySource A U = ψ := by
      simp only [ψ, SeedGraphPath.boundarySource, seedExteriorUnit, seedExteriorVector, c, A, hGram, hAm]
    have hlow := P.native_path_lower (P.patchPath x w) U hU (Nat.succ_pos n) hρ'
    rw [hSource, P.patchPath_left, P.patchPath_center, P.patchPath_right] at hlow
    let t := ‖seedTripleVector ψ.ofLp seedPathKernel (P.leftGaussian w.2)
      (P.centerGaussian w.1.1) (P.rightGaussian w.1.2)‖ ^ 2
    rw [show ENNReal.ofReal (q ^ 4) * f (transport w) = seedInverseFourth (t / q) from
      (seedInverseFourth_div_scale (sq_nonneg _) hq).symm]
    apply pow_le_pow_left₀ zero_le
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hlow)
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (q ^ 4) * f (transport w) ∂γ := lintegral_mono hPoint
    _ = ENNReal.ofReal (q ^ 4) * seedTripleMoment ψ seedPathKernel := by
      have hh : Measurable (fun w ↦ f (transport w)) := hf.comp htransport.measurable
      rw [lintegral_const_mul _ hh]
      congr 1
      exact htransport.lintegral_comp hf
    _ ≤ nativePathConditionalCost D := by
      change ENNReal.ofReal (q ^ 4) * seedTripleMoment ψ seedPathKernel ≤
        ENNReal.ofReal (q ^ 4) * bareSeedPathMoment D
      exact mul_le_mul_of_nonneg_left
        (seedTripleMoment_three_sites_bound ψ hψ seedPathKernel (bareSeedPathMoment D)
          (fun φ hφ ↦ (seedPathMoment_pure φ hφ).le)) zero_le

end PEPSProofs.ReadoutBorn
