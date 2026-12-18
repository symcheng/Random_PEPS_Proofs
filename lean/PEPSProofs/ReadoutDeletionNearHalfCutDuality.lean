import PEPSProofs.ReadoutDeletionNearHalfSupport
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Recover the conditional Gaussian bound from its estimates under
all nonnegative weights carried by the exterior tensors. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

theorem readoutCut_bound_of_all_exterior_weights (C : Finset V)
    (f : gaussianGraphSamples G D 2 → ℝ≥0∞) (hf : Measurable f) (K : ℝ≥0∞)
    (hWeighted : ∀ g : gaussianGraphSamples G D 2 → ℝ≥0∞,
      Measurable g → deletionExteriorWeight D C g →
        (∫⁻ z, g z * f z ∂gaussianGraphLaw G D 2) ≤ K * ∫⁻ z, g z ∂gaussianGraphLaw G D 2) :
    ∀ᵐ y ∂readoutCutOutsideLaw G D C,
      (∫⁻ x, f ((readoutCutIso G D C).symm (x, y)) ∂readoutCutInsideLaw G D C) ≤ K := by
  let e := readoutCutIso G D C
  let μ := readoutCutInsideLaw G D C
  let ν := readoutCutOutsideLaw G D C
  let F (y : ReadoutCutOutside G D C) := ∫⁻ x, f (e.symm (x, y)) ∂μ
  have hfm : Measurable (fun z ↦ f (e.symm z)) := hf.comp e.symm.measurable
  have hF : Measurable F := hfm.lintegral_prod_left'
  have hIso := (readoutCutIso_measurePreserving (G := G) D C).symm e
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF ?_
  intro s hs _
  let I : ReadoutCutOutside G D C → ℝ≥0∞ := s.indicator 1
  let g (z : gaussianGraphSamples G D 2) := I (e z).2
  have hI : Measurable I := measurable_const.indicator hs
  have hg : Measurable g := hI.comp (measurable_snd.comp e.measurable)
  have hgout : deletionExteriorWeight D C g := by
    intro x y hxy
    apply congrArg I
    exact funext fun v ↦ hxy v.val v.property
  have hG (z : ReadoutCutInside G D C × ReadoutCutOutside G D C) : g (e.symm z) = I z.2 := by
    simp only [g, e.apply_symm_apply]
  have hFsl (y : ReadoutCutOutside G D C) : Measurable (fun x : ReadoutCutInside G D C ↦ f (e.symm (x, y))) :=
    hfm.comp (measurable_id.prodMk measurable_const)
  have hLm : Measurable (fun z ↦ g z * f z) := hg.mul hf
  have hLmp : Measurable (fun z ↦ g (e.symm z) * f (e.symm z)) := hLm.comp e.symm.measurable
  have hGmp : Measurable (fun z ↦ g (e.symm z)) := hg.comp e.symm.measurable
  have h := hWeighted g hg hgout
  rw [← hIso.lintegral_comp hLm, ← hIso.lintegral_comp hg, lintegral_prod_symm' _ hLmp,
    lintegral_prod_symm' _ hGmp] at h
  simp_rw [hG, lintegral_const_mul _ (hFsl _), lintegral_const, measure_univ, mul_one] at h
  have hIf (y : ReadoutCutOutside G D C) : I y * F y = s.indicator F y := by
    by_cases hy : y ∈ s <;> simp [I, hy]
  change (∫⁻ y, I y * F y ∂ν) ≤ K * ∫⁻ y, I y ∂ν at h
  simp_rw [hIf, lintegral_indicator hs] at h
  change (∫⁻ y in s, F y ∂ν) ≤ _
  simpa only [I, lintegral_indicator_one hs, setLIntegral_const] using h

end PEPSProofs.ReadoutBorn
