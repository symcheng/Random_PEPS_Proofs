import PEPSProofs.CheckerboardReferenceLift
import PEPSProofs.CheckerboardDeletionIdentity

/-! Simultaneous transport of two spectator marginals for any bond
dimension. The common change of variables also fixes the root tensor. -/

open Matrix MeasureTheory PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)

abbrev SpectProfile (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}

abbrev SpectRotation (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    checkerboardMixedSpectatorUnitary c x H D p v

variable (U : SpectProfile c x) (Q : SpectRotation c x H D p)

open scoped Classical

theorem grouped_trace (A : SiteRows G D p) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let d := c.fullDeletion x
    let e := d.augmentedRegisterEquiv (D := D) (p := p) S
    partialTraceRight ((d.groupedDensity A U.val S).submatrix e e) = d.cutState A U.val := by
  intro S d e
  rw [Cut.groupedDensity, Matrix.submatrix_submatrix]
  have he : e.symm ∘ e = id := funext fun q ↦ e.symm_apply_apply q
  rw [he, Matrix.submatrix_id_id]
  exact d.partialTrace_augmentedState A U.val S U.property

theorem mixed_transport [NeZero D] :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z, R z x = z x) ∧
      ∀ (z : gaussianGraphSamples G D p) (U : SpectProfile c x),
        bornTiltWeight (gaussianGraphRows (R z)) H (U.val \ (c.fullDeletion x).removed) h =
          bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h ∧
        checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows (R z)) H h) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows (R z)) U.val) := by
  obtain ⟨R, hR, hfix, hState⟩ := checkerboardMixedSpectatorJointRotation_cutTraces c x hx H h Q
  refine ⟨R, hR, hfix, fun z U ↦ ?_⟩
  have ht := hState U.val U.property z
  dsimp only at ht
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  have hb : M.2 U = d.groupedDensity (bornDefectRows (gaussianGraphRows (R z)) H h) U.val S :=
    ht.2.2.2.symm
  have ha : M.1 U = d.groupedDensity (gaussianGraphRows (R z)) U.val S := ht.2.2.1.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d, ht.1, ht.2.1]
  · dsimp only [checkerboardMixedRotatedChildBornMarginal]
    rw [hb, grouped_trace c x U]
  · dsimp only [checkerboardMixedRotatedReferenceMarginal]
    rw [ha, grouped_trace c x U]

/-- In the absence of any Born history, the two transported marginals
coincide for every profile. -/
theorem empty_transport [NeZero D] (W : SpectRotation c x ∅ D p) :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧ (∀ z, R z x = z x) ∧
      ∀ (z : gaussianGraphSamples G D p) (U : SpectProfile c x),
        checkerboardMixedRotatedChildBornMarginal c x hx ∅ (emptySpectatorHistory V p) W z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
            (gaussianGraphRows (R z)) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx ∅ (emptySpectatorHistory V p) W z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
            (gaussianGraphRows (R z)) U.val) := by
  obtain ⟨R,hR,hfix,he⟩ := mixed_transport c x hx ∅ (emptySpectatorHistory V p) W
  refine ⟨R,hR,hfix,fun z U ↦ ⟨?_,(he z U).2.2⟩⟩
  simpa only [emptySpectatorHistory_rows] using (he z U).2.1

end PEPSProofs.LowCorner
