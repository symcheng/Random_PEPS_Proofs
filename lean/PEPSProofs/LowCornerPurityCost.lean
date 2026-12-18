import PEPSProofs.LowCornerPurityBranch
import PEPSProofs.LowCornerPurityNative
import PEPSProofs.LowCornerStepMass

/-! The two outer branch bounds expressed with the actual numbered
marginals. The spectator readout uses its own normalized Haar measure. -/

open Matrix MeasureTheory Finset PEPSProofs.ReadoutBorn
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open FrontierFive (Cut)
open FrontierHaar (boundaryHaar)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)

abbrev numberedState (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U : Finset V) :=
  checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) ∅ U
    (emptySpectatorHistory V p) hD hp

theorem numberedState_partial (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U : SpectProfile c x) :
    partialTraceRight (numberedState c x hx hD hp z U.val) =
      partialTraceRight (checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows z) U.val)) := by
  have he := checkerboardBorn_freshMarginal_eq_cutState c x hx (gaussianGraphRows z)
    ∅ (emptySpectatorHistory V p) hD hp U
  rw [emptySpectatorHistory_rows] at he
  exact he.symm

theorem numberedState_purity (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U : SpectProfile c x) :
    ‖partialTraceRight (numberedState c x hx hD hp z U.val)‖ ^ 2 =
      ‖inputDensity c x hx (gaussianGraphRows z) U.val‖ ^ 2 := by
  rw [numberedState_partial, partialTrace_eq_coefficient_transpose, Matrix.frobenius_norm_transpose]
  rfl

private theorem partial_sub {I R : Type*} [Fintype R]
    (A B : Matrix (I × R) (I × R) ℂ) :
    partialTraceRight (A - B) = partialTraceRight A - partialTraceRight B := by
  exact (Matrix.partialTraceRightLM (α := I) (β := R)).map_sub A B

theorem numberedState_scalar (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U U' : SpectProfile c x) :
    let B := numberedState c x hx hD hp z
    frobeniusNormSq (partialTraceRight (B U.val - B U'.val)) =
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
        (c.child x J false).observedErrorAt (gaussianGraphRows z) U.val U'.val := by
  intro B
  unfold B
  rw [partial_sub, numberedState_partial, numberedState_partial, ← partial_sub]
  exact scalar_mass_eq_children c x hx (gaussianGraphRows z) U.val U'.val

def childSum (U U' : Finset V) (keep : Bool) (z : gaussianGraphSamples G D p) : ℝ :=
  ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card *
    (c.child x J keep).observedErrorAt (gaussianGraphRows z) U U'

open Classical in
theorem native_change (hD : 1 < D) (hp : 2 ≤ p) (U U' T : SpectProfile c x)
    (Q : SpectRotation c x ∅ D p) :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      ∀ z, nativeEnergy c x hx ∅ (emptySpectatorHistory V p) U U' Q z =
          childSum c x U.val U'.val true (R z) ∧
        inputDensity c x hx (gaussianGraphRows z) T.val =
          inputDensity c x hx (gaussianGraphRows (R z)) T.val := by
  obtain ⟨R,hR,_,he⟩ := empty_transport c x hx Q
  refine ⟨R,hR,fun z ↦ ⟨?_,?_⟩⟩
  · simp only [nativeEnergy, (he z U).1, (he z U').1]
    exact matrix_mass_eq_children c x hx (gaussianGraphRows (R z)) U.val U'.val
  · have ht := checkerboardMixedRotatedBorn_freshMarginal_eq_unrotated c x hx ∅
      (emptySpectatorHistory V p) hD hp Q z T
    rw [(he z T).1, emptySpectatorHistory_rows] at ht
    exact congrArg Matrix.transpose ht.symm


private theorem measurable_weighted_uncurry {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    {P : Ω → ℝ} {E : K → Ω → ℝ} (hP : Measurable P) (hE : Measurable (Function.uncurry E)) :
    Measurable (Function.uncurry (fun u z ↦ P z * E u z)) := by
  exact (hP.comp measurable_snd).mul hE

/-- The fresh marginal is fixed by every spectator rotation, so its
purity can remain inside the transported expectation. -/
theorem spectator_identity (hD : 1 < D) (hp : 2 ≤ p) (U U' T : SpectProfile c x) (a : ℝ) :
    let μ := gaussianGraphLaw G D p
    let es := checkerboardMixedHaarList c x ∅ hD hp
    let B := numberedState c x hx hD hp
    let f := fun z : gaussianGraphSamples G D p ↦
      (1 + a * ‖inputDensity c x hx (gaussianGraphRows z) T.val‖ ^ 2) *
        childSum c x U.val U'.val true z
    let f' := fun z : gaussianGraphSamples G D p ↦
      (1 + a * ‖partialTraceRight (B z T.val)‖ ^ 2) *
        ∫ W, spectatorEnergy es (B z U.val - B z U'.val) W ∂boundaryHaar es
    Integrable f μ → Integrable f' μ ∧ (∫ z, f' z ∂μ) = ∫ z, f z ∂μ := by
  intro μ es B f f' hf
  let ν := checkerboardMixedSpectatorHaarLaw c x ∅ D p
  let P := fun z : gaussianGraphSamples G D p ↦
    1 + a * ‖inputDensity c x hx (gaussianGraphRows z) T.val‖ ^ 2
  let g := fun (Q : SpectRotation c x ∅ D p) z ↦
    P z * nativeEnergy c x hx ∅ (emptySpectatorHistory V p) U U' Q z
  have hP : Measurable P := measurable_const.add
    ((measurable_inputPurity c x hx T.val).const_mul a)
  have hm := measurable_weighted_uncurry hP
    (measurable_nativeEnergy (D := D) c x hx ∅ (emptySpectatorHistory V p) U U')
  have eq : f' = fun z ↦ ∫ Q, g Q z ∂ν := by
    funext z
    unfold f' g B P
    rw [integral_const_mul, numberedState_purity]
    exact congrArg (P z * ·)
      (nativeEnergy_integral c x hx ∅ (emptySpectatorHistory V p) U U' hD hp z).symm
  rw [eq]
  refine transported_average ν (g := g) hf hm fun Q ↦ ?_
  obtain ⟨R, hR, he⟩ := native_change c x hx hD hp U U' T Q
  refine ⟨R, hR, funext fun z ↦ ?_⟩
  simp only [g, P, f, Function.comp_apply, (he z).1, (he z).2]

/-- Weighted error of the scalar branch after tracing the spectators. -/
theorem scalar_weighted (h : Pair D p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' T : Finset V) (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T)
    (hspec : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U)
    (hspec' : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U')
    (hspecT : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ T) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
    let B := numberedState c x hx h.bounds.1 h.bounds.2.2.1
    let g := fun z : gaussianGraphSamples G D p ↦
      (1 + (excess k : ℝ) * ‖partialTraceRight (B z T)‖ ^ 2) *
        frobeniusNormSq (partialTraceRight (B z U - B z U'))
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤
      branch D p c x false (fun d ↦ d.gaussianErrorMean (D := D) (p := p) U U') := by
  intro μ k B g
  have hg : g = fun z : gaussianGraphSamples G D p ↦
      (1 + (excess k : ℝ) * ‖inputDensity c x hx (gaussianGraphRows z) T‖ ^ 2) *
        childSum c x U U' false z := by
    funext z
    exact congrArg₂ (· * ·)
      (congrArg (fun r ↦ 1 + (excess k : ℝ) * r)
        (numberedState_purity c x hx h.bounds.1 h.bounds.2.2.1 z ⟨T,hspecT⟩))
      (numberedState_scalar c x hx h.bounds.1 h.bounds.2.2.1 z ⟨U,hspec⟩ ⟨U',hspec'⟩)
  rw [hg]
  exact branch_weighted h c x hx U U' T false hdeg ho hU hU' hT

/-- Weighted spectator energy of the matrix branch under the product
Haar law, with the same numbered inputs as the scalar branch. -/
theorem spectator_weighted (h : Pair D p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' T : Finset V) (hdeg : G.degree x = 4) (ho : 0 < (c.profile x).1)
    (hU : c.freshNeighbors x ⊆ U) (hU' : c.freshNeighbors x ⊆ U') (hT : c.freshNeighbors x ⊆ T)
    (hspec : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U)
    (hspec' : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U')
    (hspecT : (checkerboardSpectatorCut c x).selectedEndpoints ⊆ T) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ ((c.profile x).1 + (c.profile x).2)
    let B := numberedState c x hx h.bounds.1 h.bounds.2.2.1
    let es := checkerboardMixedHaarList c x ∅ h.bounds.1 h.bounds.2.2.1
    let g := fun z : gaussianGraphSamples G D p ↦
      (1 + (excess k : ℝ) * ‖partialTraceRight (B z T)‖ ^ 2) *
        ∫ W, spectatorEnergy es (B z U - B z U') W ∂boundaryHaar es
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤
      branch D p c x true (fun d ↦ d.gaussianErrorMean (D := D) (p := p) U U') := by
  intro μ k B es g
  obtain ⟨hi,hb⟩ := branch_weighted h c x hx U U' T true hdeg ho hU hU' hT
  obtain ⟨hi',he⟩ := spectator_identity c x hx h.bounds.1 h.bounds.2.2.1
    ⟨U,hspec⟩ ⟨U',hspec'⟩ ⟨T,hspecT⟩ (excess k) hi
  exact ⟨hi', he.trans_le hb⟩

end PEPSProofs.LowCorner
