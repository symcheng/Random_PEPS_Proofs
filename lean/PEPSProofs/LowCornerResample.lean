import PEPSProofs.LowCornerGraph
import PEPSProofs.CheckerboardSignedFubini

/-! Replacing the chosen root by a fresh sample while preserving the
full law. The two input states share both the site and all rotations. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)
open FrontierTracelessBasis (Direction numberedObservable)

open FrontierFive (Cut indexedObservable)
open UniformFrontier (haar)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)

open scoped Classical

variable [NeZero D] [NeZero p] (U U' : SpectProfile c x)

omit [NeZero D] [NeZero p] in
theorem replace_child (z : gaussianGraphSamples G D p) (u : gaussianGraphSiteSample G D p x) :
    checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState (gaussianGraphRows z) U.val) =
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows (cbWardReplace (G := G) (D := D) (p := p) x z u)) U.val) := by
  symm
  apply checkerboardChildMarginal_congr_off_root c x hx (D := D) (p := p)
  intro v hv
  funext t j
  simp only [gaussianGraphRows, cbWard_replace_off x z u v hv]

omit [NeZero D] [NeZero p] in
theorem resample_rows (W : SpectRotation c x ∅ D p) (z y : gaussianGraphSamples G D p)
    (he : checkerboardMixedRotatedChildBornMarginal c x hx ∅ (emptySpectatorHistory V p) W z U =
      checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState (gaussianGraphRows y) U.val))
    (u : gaussianGraphSiteSample G D p x) (j : c.OtherSelectedEdge x → Direction D) :
    trialRows c x hx U z (W, u) j = parentRows c x hx (cbWardReplace x y u) U.val j := by
  unfold trialRows parentRows measuredRows
  dsimp only
  rw [he, replace_child c x hx U y u, cbWard_replace_root]

theorem trial_preserving (hu : x ∈ U.val) (hb : x ∈ U'.val) (W : SpectRotation c x ∅ D p) :
    let μ := gaussianGraphLaw G D p
    let ν := gaussianGraphSiteLaw G D p x
    ∃ R : gaussianGraphSamples G D p × gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p,
      MeasurePreserving R (μ.prod ν) μ ∧ ∀ z,
      trial c x hx U U' z.1 (W, z.2) = c.observedErrorAt (gaussianGraphRows (R z)) U.val U'.val := by
  intro μ ν
  obtain ⟨R, hR, _, he⟩ := empty_transport c x hx W
  let F (z : gaussianGraphSamples G D p × gaussianGraphSiteSample G D p x) :=
    cbWardReplace x (R z.1) z.2
  have hf : MeasurePreserving F (μ.prod ν) μ :=
    (cbWard_replace_preserving G x p D).comp (hR.prod (MeasurePreserving.id _))
  refine ⟨F, hf, fun z ↦ ?_⟩
  rw [observedErrorAt_eq_parentRows c x hx _ _ _ hu hb]
  unfold trial
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [resample_rows c x hx U W z.1 (R z.1) (he z.1 U).1 z.2 j,
    resample_rows c x hx U' W z.1 (R z.1) (he z.1 U').1 z.2 j]

def conditionalError (z : gaussianGraphSamples G D p) :=
  ∫ q, trial c x hx U U' z q ∂trialLaw c x D p

theorem error_resampling (hp : 2 ≤ p) (hu : x ∈ U.val) (hb : x ∈ U'.val) :
    let μ := gaussianGraphLaw G D p
    Integrable (conditionalError c x hx U U') μ ∧
      c.gaussianErrorMean (D := D) (p := p) U.val U'.val =
        ∫ z, conditionalError c x hx U U' z ∂μ := by
  intro μ
  let ν := checkerboardMixedSpectatorHaarLaw c x ∅ D p
  let ρ := gaussianGraphSiteLaw G D p x
  let f (z : gaussianGraphSamples G D p) := c.observedErrorAt (gaussianGraphRows z) U.val U'.val
  let g (z : gaussianGraphSamples G D p × RootTrial c x D p) := trial c x hx U U' z.1 z.2
  have hi : Integrable f μ := c.integrable_gaussianErrorAt hp U.val U'.val
  have hm : Measurable g := trial_measurable c x hx U U'
  have h := cbSigned_nested_average (ν := ν) (ρ := ρ) (μ := μ) hi hm
    (trial_preserving c x hx U U' hu hb)
  refine ⟨h.1.integral_prod_left, ?_⟩
  exact h.2.symm.trans (integral_prod g h.1)

end PEPSProofs.LowCorner
