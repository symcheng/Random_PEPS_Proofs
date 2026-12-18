import PEPSProofs.ReadoutDeletionSupport

/-! A product-law split along a fixed set of sites. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev ReadoutCutInside (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :=
  (v : C) → gaussianGraphSiteSample G D 2 v.val

abbrev ReadoutCutOutside (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :=
  (v : {v // v ∉ C}) → gaussianGraphSiteSample G D 2 v.val

def readoutCutIso (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :
    gaussianGraphSamples G D 2 ≃ᵐ ReadoutCutInside G D C × ReadoutCutOutside G D C :=
  MeasurableEquiv.piEquivPiSubtypeProd _ (fun v ↦ v ∈ C)

def readoutCutInsideLaw (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :
    Measure (ReadoutCutInside G D C) := by
  let _ : Fintype {v // v ∈ C} := Subtype.fintype (fun v ↦ v ∈ C)
  exact Measure.pi (fun v : {v // v ∈ C} ↦ gaussianGraphSiteLaw G D 2 v.val)

def readoutCutOutsideLaw (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :
    Measure (ReadoutCutOutside G D C) := Measure.pi (fun v : {v // v ∉ C} ↦ gaussianGraphSiteLaw G D 2 v.val)

instance readoutCutInsideLaw_prob (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :
    IsProbabilityMeasure (readoutCutInsideLaw G D C) := by
  let _ : Fintype {v // v ∈ C} := Subtype.fintype (fun v ↦ v ∈ C)
  let _ (v : C) : IsProbabilityMeasure (gaussianGraphSiteLaw G D 2 v.val) :=
    inferInstanceAs (IsProbabilityMeasure (QICLean.ComplexGaussian.law (Fin 2 × Fin (Fintype.card (SiteIndex G D v.val)))))
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun v : {v // v ∈ C} ↦ gaussianGraphSiteLaw G D 2 v.val)))

instance readoutCutOutsideLaw_prob (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (C : Finset V) :
    IsProbabilityMeasure (readoutCutOutsideLaw G D C) := by
  let _ (v : {v // v ∉ C}) : IsProbabilityMeasure (gaussianGraphSiteLaw G D 2 v.val) :=
    inferInstanceAs (IsProbabilityMeasure (QICLean.ComplexGaussian.law (Fin 2 × Fin (Fintype.card (SiteIndex G D v.val)))))
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun v : {v // v ∉ C} ↦ gaussianGraphSiteLaw G D 2 v.val)))

theorem readoutCutIso_measurePreserving (D : ℕ) (C : Finset V) :
    MeasurePreserving (readoutCutIso G D C) (gaussianGraphLaw G D 2)
      ((readoutCutInsideLaw G D C).prod (readoutCutOutsideLaw G D C)) := by
  let _ (v : V) : IsProbabilityMeasure (gaussianGraphSiteLaw G D 2 v) :=
    inferInstanceAs (IsProbabilityMeasure (QICLean.ComplexGaussian.law (Fin 2 × Fin (Fintype.card (SiteIndex G D v)))))
  simpa only [readoutCutIso, gaussianGraphLaw, readoutCutInsideLaw, readoutCutOutsideLaw] using
    measurePreserving_piEquivPiSubtypeProd (gaussianGraphSiteLaw G D 2) (fun v ↦ v ∈ C)

theorem readoutCutIso_symm_inside {D : ℕ} (C : Finset V) (x : ReadoutCutInside G D C)
    (y : ReadoutCutOutside G D C) (v : C) :
    (readoutCutIso G D C).symm (x, y) v.val = x v :=
  congrFun (congrArg Prod.fst ((readoutCutIso G D C).apply_symm_apply (x, y))) v

theorem readoutCutIso_symm_outside {D : ℕ} (C : Finset V) (x : ReadoutCutInside G D C)
    (y : ReadoutCutOutside G D C) (v : {v // v ∉ C}) :
    (readoutCutIso G D C).symm (x, y) v.val = y v :=
  congrFun (congrArg Prod.snd ((readoutCutIso G D C).apply_symm_apply (x, y))) v

/-- A uniform bound on the conditional integral can be integrated
against any weight using only the exterior coordinates. -/
theorem readoutCut_weighted_bound {D : ℕ} (C : Finset V)
    (f g : gaussianGraphSamples G D 2 → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hExterior : deletionExteriorWeight D C g) (K : ℝ≥0∞)
    (hSlice : ∀ᵐ y ∂readoutCutOutsideLaw G D C,
      (∫⁻ x, f ((readoutCutIso G D C).symm (x, y)) ∂readoutCutInsideLaw G D C) ≤ K) :
    (∫⁻ z, g z * f z ∂gaussianGraphLaw G D 2) ≤ K * ∫⁻ z, g z ∂gaussianGraphLaw G D 2 := by
  let e := readoutCutIso G D C
  let μ := readoutCutInsideLaw G D C
  let ν := readoutCutOutsideLaw G D C
  let g' (y : ReadoutCutOutside G D C) := g (e.symm (0, y))
  have hIso := (readoutCutIso_measurePreserving (G := G) D C).symm e
  have hg' : Measurable g' := hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hgEq (x y₁) : g (e.symm (x, y₁)) = g' y₁ := by
    apply hExterior
    intro v hv
    exact (readoutCutIso_symm_outside C x y₁ ⟨v, hv⟩).trans
      (readoutCutIso_symm_outside C 0 y₁ ⟨v, hv⟩).symm
  have hf' (y : ReadoutCutOutside G D C) :
      Measurable (fun x : ReadoutCutInside G D C ↦ f (e.symm (x, y))) :=
    hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hm : Measurable (fun z ↦ g z * f z) := hg.mul hf
  have hm' : Measurable (fun z ↦ g (e.symm z) * f (e.symm z)) := hm.comp e.symm.measurable
  have hgm : Measurable (fun z ↦ g (e.symm z)) := hg.comp e.symm.measurable
  rw [← hIso.lintegral_comp hm, ← hIso.lintegral_comp hg,
    lintegral_prod_symm' _ hm', lintegral_prod_symm' _ hgm]
  simp_rw [hgEq, lintegral_const_mul _ (hf' _), lintegral_const, measure_univ, mul_one]
  rw [← lintegral_const_mul K hg']
  exact lintegral_mono_ae (hSlice.mono fun y hy ↦
    (mul_le_mul_of_nonneg_left hy (show 0 ≤ g' y from zero_le)).trans_eq (mul_comm _ _))

/-- An observable supported on the refreshed region has the same integral
after the outside tensor coordinates are fixed. -/
theorem readoutCut_inside_integral_eq {D : ℕ} (C : Finset V)
    (f : gaussianGraphSamples G D 2 → ℝ≥0∞) (hf : Measurable f)
    (hInside : ∀ x y, (∀ v ∈ C, x v = y v) → f x = f y)
    (y : ReadoutCutOutside G D C) :
    (∫⁻ x, f ((readoutCutIso G D C).symm (x, y)) ∂readoutCutInsideLaw G D C) =
      ∫⁻ z, f z ∂gaussianGraphLaw G D 2 := by
  let e := readoutCutIso G D C
  have hIso := (readoutCutIso_measurePreserving (G := G) D C).symm e
  have heq (x : ReadoutCutInside G D C) (y' : ReadoutCutOutside G D C) :
      f (e.symm (x, y')) = f (e.symm (x, y)) := by
    apply hInside
    intro v hv
    exact (readoutCutIso_symm_inside C x y' ⟨v, hv⟩).trans
      (readoutCutIso_symm_inside C x y ⟨v, hv⟩).symm
  have hm : Measurable (fun z ↦ f (e.symm z)) := hf.comp e.symm.measurable
  rw [← hIso.lintegral_comp hf, lintegral_prod _ hm.aemeasurable]
  simp_rw [heq, lintegral_const, measure_univ, mul_one]
  rfl

end PEPSProofs.ReadoutBorn
