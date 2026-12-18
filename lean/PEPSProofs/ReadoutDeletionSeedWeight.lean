import PEPSProofs.ReadoutDeletionSeedSplit
import PEPSProofs.ReadoutDeletionPlan

/-! The conditional initial path estimate can be multiplied by any
nonnegative exterior weight, including the remaining deletion factors. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

set_option maxHeartbeats 1600000 in
theorem nativeSeed_weighted_bound (P : SeedGraphPath (G := G)) (q : ℝ) (D : ℕ) (U : Finset V)
    (hU : P.sites ⊆ U) (W : gaussianGraphSamples G (D + 1) 2 → ℝ≥0∞) (hW : Measurable W)
    (hExterior : deletionExteriorWeight (D + 1) P.sites W) :
    (∫⁻ x, W x * deletionReciprocal q (fun _ ↦ none) U (U \ P.sites) x ∂gaussianGraphLaw G (D + 1) 2) ≤
      nativePathConditionalCost (D + 1) * ∫⁻ x, W x ∂gaussianGraphLaw G (D + 1) 2 := by
  let d := D + 1
  let e := P.pathSampleSplit d
  let μ := P.outsidePathLaw d
  let ν := P.freshPathLaw d
  let _ (v : (seedCut (G := G) P.sites).Remaining) : SigmaFinite (gaussianGraphSiteLaw G d 2 v.val) :=
    inferInstanceAs (SigmaFinite (law (Fin 2 × Fin (Fintype.card (SiteIndex G d v.val)))))
  let _ : SFinite μ :=
    inferInstanceAs (SFinite (Measure.pi fun v : (seedCut (G := G) P.sites).Remaining ↦ gaussianGraphSiteLaw G d 2 v.val))
  let _ (i : Fin 3) : IsProbabilityMeasure (gaussianGraphSiteLaw G d 2 (P.vertex i).val) :=
    inferInstanceAs (IsProbabilityMeasure (law (Fin 2 × Fin (Fintype.card (SiteIndex G d (P.vertex i).val)))))
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure
    (((gaussianGraphSiteLaw G d 2 (P.vertex 1).val).prod (gaussianGraphSiteLaw G d 2 (P.vertex 2).val)).prod
      (gaussianGraphSiteLaw G d 2 (P.vertex 0).val)))
  let _ : SFinite ν := inferInstance
  let f (z : P.OutsidePathSamples d × P.FreshPathSamples d) :=
    deletionReciprocal q (fun _ ↦ none) U (U \ P.sites) (e.symm z)
  let g (r : P.OutsidePathSamples d) := W (e.symm (r, 0))
  have he : MeasurePreserving e.symm (μ.prod ν) (gaussianGraphLaw G d 2) :=
    (P.pathSampleSplit_measurePreserving d).symm e
  have hf : Measurable f := (deletionReciprocal_measurable _ _ _ _).comp e.symm.measurable
  have hg : Measurable g := hW.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hExt (z : P.OutsidePathSamples d × P.FreshPathSamples d) : W (e.symm z) = g z.1 := by
    apply hExterior
    intro v hv
    let u : (seedCut (G := G) P.sites).Remaining := ⟨v, hv⟩
    exact (P.pathSampleSplit_symm_outside z.1 z.2 u).trans
      (P.pathSampleSplit_symm_outside z.1 0 u).symm
  have hSeed := seedNativePath_inverse_fourth_ae P (n := D) U hU
  have hSeed' := he.quasiMeasurePreserving.ae hSeed
  have hBound : ∀ᵐ r ∂μ, (∫⁻ x, f (r, x) ∂ν) ≤ nativePathConditionalCost d := by
    filter_upwards [Measure.ae_ae_of_ae_prod hSeed'] with r hr
    obtain ⟨a, ha⟩ := hr.exists
    have heq (w : P.FreshPathSamples d) : f (r, w) =
        seedInverseFourth (partialContraction (gaussianGraphRows (P.patchPath (e.symm (r, a)) w)) U /
          partialContraction (gaussianGraphRows (P.patchPath (e.symm (r, a)) w)) (U \ P.sites)) := by
      simp only [f, deletionReciprocal, deletionContraction, contraction_empty_history, e,
        P.pathSampleSplit_symm_eq_patch r a w]
    simpa only [heq] using ha
  have hIg : (∫⁻ z, W (e.symm z) ∂μ.prod ν) = ∫⁻ r, g r ∂μ := by
    simp_rw [hExt]
    have hgm : Measurable (fun z : P.OutsidePathSamples d × P.FreshPathSamples d ↦ g z.1) := hg.comp measurable_fst
    rw [lintegral_prod _ hgm.aemeasurable]
    simp
  have hFun : Measurable (fun x : gaussianGraphSamples G d 2 ↦
      W x * deletionReciprocal q (fun _ ↦ none) U (U \ P.sites) x) :=
    hW.mul (deletionReciprocal_measurable _ _ _ _)
  rw [← he.lintegral_comp hFun, ← he.lintegral_comp hW, hIg]
  change (∫⁻ z, W (e.symm z) * f z ∂μ.prod ν) ≤ _
  simp_rw [hExt]
  exact readout_weighted_lintegral_prod_bound μ ν f hf g hg _ hBound

/-- The grouped fully traced seed is followed by the native single-site
deletion order. The exterior weight is independent of every removed site. -/
theorem nativeSeedThenDeletion_weighted_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (P : SeedGraphPath (G := G)) (D : ℕ) {U T : Finset V} (hU : P.sites ⊆ U)
    (tail : NativeDeletionPlan G (D + 1) (U \ P.sites) T)
    (W : gaussianGraphSamples G (D + 1) 2 → ℝ≥0∞) (hW : Measurable W)
    (hExterior : deletionExteriorWeight (D + 1) (U \ T) W) :
    (∫⁻ x, W x * deletionReciprocal q (fun _ ↦ none) U T x ∂gaussianGraphLaw G (D + 1) 2) ≤
      (nativePathConditionalCost (D + 1) * tail.cost (fun _ ↦ none)) *
        ∫⁻ x, W x ∂gaussianGraphLaw G (D + 1) 2 := by
  let μ := gaussianGraphLaw G (D + 1) 2
  let h : V → Option (Fin 2) := fun _ ↦ none
  let M := U \ P.sites
  let F x := W x * deletionReciprocal q h M T x
  have hT := tail.final_subset_initial
  have hSubsetSeed : P.sites ⊆ U \ T := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hU hv, fun ht ↦ (Finset.mem_sdiff.mp (hT ht)).2 hv⟩
  have hg : deletionExteriorWeight (D + 1) P.sites F := by
    intro x y hxy
    have hW' := (deletionExteriorWeight_mono hSubsetSeed hExterior) x y hxy
    have hM' : deletionContraction q h M x = deletionContraction q h M y :=
      deletionContraction_congr _ _ _ (fun v hv ↦ hxy v (Finset.mem_sdiff.mp hv).2)
    have hT' : deletionContraction q h T x = deletionContraction q h T y :=
      deletionContraction_congr _ _ _ (fun v hv ↦ hxy v (Finset.mem_sdiff.mp (hT hv)).2)
    simp only [F, deletionReciprocal, hW', hM', hT']
  have hAfter : deletionExteriorWeight (D + 1) (M \ T) W :=
    deletionExteriorWeight_mono (Finset.sdiff_subset_sdiff_left T Finset.sdiff_subset) hExterior
  have hSplit :
      (fun x ↦ W x * deletionReciprocal q h U T x) =ᵐ[μ]
        (fun x ↦ F x * deletionReciprocal q h U M x) := by
    filter_upwards [deletionReciprocal_mul_ae hq hq₁ (Nat.succ_ne_zero D) h U M T] with x hx
    rw [hx]
    simp only [F]
    ac_rfl
  change (∫⁻ x, W x * deletionReciprocal q h U T x ∂μ) ≤ _
  rw [lintegral_congr_ae hSplit]
  calc
    _ ≤ nativePathConditionalCost (D + 1) * ∫⁻ x, F x ∂μ :=
      nativeSeed_weighted_bound P q D U hU F (hW.mul (deletionReciprocal_measurable _ _ _ _)) hg
    _ ≤ nativePathConditionalCost (D + 1) * (tail.cost h * ∫⁻ x, W x ∂μ) :=
      mul_le_mul_of_nonneg_left (nativeDeletionPlan_weighted_bound hq hq₁ (Nat.succ_ne_zero D)
        h tail W hW hAfter) zero_le
    _ = _ := (mul_assoc _ _ _).symm

end PEPSProofs.ReadoutBorn
