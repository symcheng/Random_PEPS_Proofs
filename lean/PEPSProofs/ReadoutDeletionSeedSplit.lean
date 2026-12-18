import PEPSProofs.ReadoutSeedNativeTorus

/-! Isolate the three native Gaussian site samples in the full graph product
law. The exterior is preserved as a separate independent factor. -/

open MeasureTheory QICLean.ComplexGaussian

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace SeedGraphPath

abbrev OutsidePathSamples (P : SeedGraphPath (G := G)) (D : ℕ) :=
  (v : (seedCut (G := G) P.sites).Remaining) → gaussianGraphSiteSample G D 2 v.val

def outsidePathLaw (P : SeedGraphPath (G := G)) (D : ℕ) : Measure (P.OutsidePathSamples D) :=
  Measure.pi fun v : (seedCut (G := G) P.sites).Remaining ↦ gaussianGraphSiteLaw G D 2 v.val

private def pathInsideIndex (P : SeedGraphPath (G := G)) :
    Fin 3 ≃ {v : V // ¬(v ∉ P.sites)} :=
  P.vertex.trans (Equiv.subtypeEquivRight (fun _ ↦ by simp [seedCut]))

private def pathMeasuredTriple {A : Fin 3 → Type*} [∀ i, MeasurableSpace (A i)] :
    ((i : Fin 3) → A i) ≃ᵐ (A 1 × A 2) × A 0 :=
  (MeasurableEquiv.piFinSuccAbove A 0).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piFinTwo (fun i ↦ A (Fin.succAbove 0 i)))).trans MeasurableEquiv.prodComm)

private theorem pathMeasuredTriple_apply {A : Fin 3 → Type*} [∀ i, MeasurableSpace (A i)]
    (f : (i : Fin 3) → A i) :
    pathMeasuredTriple f = ((f 1, f 2), f 0) := rfl

def pathSampleSplit (P : SeedGraphPath (G := G)) (D : ℕ) :
    gaussianGraphSamples G D 2 ≃ᵐ P.OutsidePathSamples D × P.FreshPathSamples D :=
  (MeasurableEquiv.piEquivPiSubtypeProd (gaussianGraphSiteSample G D 2) (fun v ↦ v ∉ P.sites)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (
      (MeasurableEquiv.piCongrLeft (fun v : {v : V // ¬(v ∉ P.sites)} ↦ gaussianGraphSiteSample G D 2 v.val)
        P.pathInsideIndex).symm.trans pathMeasuredTriple))

set_option maxHeartbeats 1200000 in
theorem pathSampleSplit_apply (P : SeedGraphPath (G := G)) {D : ℕ} (x : gaussianGraphSamples G D 2) :
    let r : P.OutsidePathSamples D := fun v ↦ x v.val
    let w : P.FreshPathSamples D := ((x (P.vertex 1).val, x (P.vertex 2).val), x (P.vertex 0).val)
    P.pathSampleSplit D x = (r, w) := by
  dsimp only
  rfl

theorem pathSampleSplit_measurePreserving (P : SeedGraphPath (G := G)) (D : ℕ) :
    MeasurePreserving (P.pathSampleSplit D) (gaussianGraphLaw G D 2)
      ((P.outsidePathLaw D).prod (P.freshPathLaw D)) := by
  let μ := gaussianGraphSiteLaw G D 2
  let _ (v : V) : SigmaFinite (μ v) := inferInstanceAs (SigmaFinite (law (Fin 2 × Fin (Fintype.card (SiteIndex G D v)))))
  let _ (v : {v : V // ¬(v ∉ P.sites)}) : SigmaFinite (μ v.val) := inferInstance
  let _ (v : Fin 3) : SigmaFinite (μ (P.pathInsideIndex v).val) := inferInstance
  let _ (v : (seedCut (G := G) P.sites).Remaining) : SigmaFinite (μ v.val) := inferInstance
  let _ : SFinite (P.outsidePathLaw D) :=
    inferInstanceAs (SFinite (Measure.pi fun v : (seedCut (G := G) P.sites).Remaining ↦ μ v.val))
  have h0 := measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∉ P.sites)
  have h1 := (measurePreserving_piCongrLeft (fun v : {v : V // ¬(v ∉ P.sites)} ↦ μ v.val)
    P.pathInsideIndex).symm _
  have h2 := measurePreserving_piFinSuccAbove (fun i ↦ μ (P.pathInsideIndex i).val) (0 : Fin 3)
  have h3 := (MeasurePreserving.id (μ (P.pathInsideIndex 0).val)).prod
    (measurePreserving_piFinTwo (fun i ↦ μ (P.pathInsideIndex (Fin.succAbove 0 i)).val))
  have h4 := Measure.measurePreserving_swap.comp (h3.comp h2)
  exact ((MeasurePreserving.id (P.outsidePathLaw D)).prod (h4.comp h1)).comp h0

theorem pathSampleSplit_symm_outside (P : SeedGraphPath (G := G)) {D : ℕ}
    (r : P.OutsidePathSamples D) (w : P.FreshPathSamples D) (v : (seedCut (G := G) P.sites).Remaining) :
    (P.pathSampleSplit D).symm (r, w) v.val = r v := by
  have h := (P.pathSampleSplit D).apply_symm_apply (r, w)
  rw [P.pathSampleSplit_apply] at h
  exact congrFun (congrArg Prod.fst h) v

theorem pathSampleSplit_symm_eq_patch (P : SeedGraphPath (G := G)) {D : ℕ}
    (r : P.OutsidePathSamples D) (w₀ w : P.FreshPathSamples D) :
    (P.pathSampleSplit D).symm (r, w) = P.patchPath ((P.pathSampleSplit D).symm (r, w₀)) w := by
  apply (P.pathSampleSplit D).injective
  rw [MeasurableEquiv.apply_symm_apply, pathSampleSplit_apply]
  let x := (P.pathSampleSplit D).symm (r, w₀)
  have h (v : (seedCut (G := G) P.sites).Remaining) : P.patchPath x w v.val = x v.val := by
    have hn : v.val ≠ P.a ∧ v.val ≠ P.b ∧ v.val ≠ P.c :=
      by simpa only [seedCut, Finset.mem_insert, Finset.mem_singleton, not_or] using v.property
    have ha : v.val ≠ (P.vertex 0).val := hn.1
    have hb : v.val ≠ (P.vertex 1).val := hn.2.1
    have hc : v.val ≠ (P.vertex 2).val := hn.2.2
    rw [patchPath, Function.update_of_ne hc, Function.update_of_ne hb, Function.update_of_ne ha]
  have hleft : P.patchPath x w (P.vertex 0).val = w.2 := by
    have hac : (P.vertex 0).val ≠ (P.vertex 2).val := P.ac_ne
    have hab : (P.vertex 0).val ≠ (P.vertex 1).val := G.ne_of_adj P.ab
    rw [patchPath, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
  have hcenter : P.patchPath x w (P.vertex 1).val = w.1.1 := by
    have hbc : (P.vertex 1).val ≠ (P.vertex 2).val := G.ne_of_adj P.bc
    rw [patchPath, Function.update_of_ne hbc, Function.update_self]
  have hright : P.patchPath x w (P.vertex 2).val = w.1.2 := by
    rw [patchPath, Function.update_self]
  exact Prod.ext (funext fun v ↦ (P.pathSampleSplit_symm_outside r w₀ v).symm.trans (h v).symm)
    (Prod.ext (Prod.ext hcenter.symm hright.symm) hleft.symm)

end SeedGraphPath

end PEPSProofs.ReadoutBorn
