import PEPSProofs.ReadoutDeletionJoint

/-! An observable that uses only the root support is independent of
the exterior history density under the original site-product law. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem readout_lintegral_mul_of_disjoint_sites {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → Type*} [∀ v, MeasurableSpace (A v)] [∀ v, Zero (A v)]
    (μ : ∀ v, Measure (A v)) [∀ v, IsProbabilityMeasure (μ v)] (S : Finset V)
    (f g : ((v : V) → A v) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x y, (∀ v ∈ S, x v = y v) → f x = f y)
    (hG : ∀ x y, (∀ v ∉ S, x v = y v) → g x = g y) :
    (∫⁻ x, f x * g x ∂Measure.pi μ) = (∫⁻ x, f x ∂Measure.pi μ) * (∫⁻ x, g x ∂Measure.pi μ) := by
  let X := (v : {v // v ∈ S}) → A v.val
  let Y := (v : {v // v ∉ S}) → A v.val
  let μX := Measure.pi fun v : {v // v ∈ S} ↦ μ v.val
  let μY := Measure.pi fun v : {v // v ∉ S} ↦ μ v.val
  let e : ((v : V) → A v) ≃ᵐ X × Y := MeasurableEquiv.piEquivPiSubtypeProd A (fun v ↦ v ∈ S)
  let fX (x : X) := f (e.symm (x, 0))
  let gY (y : Y) := g (e.symm (0, y))
  have hfx : Measurable fX := hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hgy : Measurable gY := hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hE := (measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ S)).symm e
  have hX (z : X × Y) (v : {v // v ∈ S}) : e.symm z v.val = z.1 v := by
    exact congrFun (congrArg Prod.fst (e.apply_symm_apply z)) v
  have hY (z : X × Y) (v : {v // v ∉ S}) : e.symm z v.val = z.2 v := by
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) v
  have h₁ (z : X × Y) : f (e.symm z) = fX z.1 := by
    apply hF
    intro v hv
    exact (hX z ⟨v, hv⟩).trans (hX (z.1, 0) ⟨v, hv⟩).symm
  have h₂ (z : X × Y) : g (e.symm z) = gY z.2 := by
    apply hG
    intro v hv
    exact (hY z ⟨v, hv⟩).trans (hY (0, z.2) ⟨v, hv⟩).symm
  rw [← hE.lintegral_comp (show Measurable (fun z ↦ f z * g z) from hf.mul hg), ← hE.lintegral_comp hf,
    ← hE.lintegral_comp hg]
  simp_rw [h₁, h₂]
  rw [lintegral_prod_mul hfx.aemeasurable hgy.aemeasurable]
  have hmx : Measurable (fun z : X × Y ↦ fX z.1) := hfx.comp measurable_fst
  have hmy : Measurable (fun z : X × Y ↦ gY z.2) := hgy.comp measurable_snd
  rw [lintegral_prod _ hmx.aemeasurable, lintegral_prod _ hmy.aemeasurable]
  simp

end PEPSProofs.ReadoutBorn
