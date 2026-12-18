import PEPSProofs.LowCornerFactors
import PEPSProofs.LowCornerPurityNative
import PEPSProofs.LowCornerStepParent

/-! A resampled root with independently rotated spectator sites.
Every coordinate is matched to the Gaussian parent and the actual child. -/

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

abbrev InIndex (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D

def liftedInput [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U : SpectProfile c x) : Joint (checkerboardMixedHaarList c x ∅ hD hp) (InIndex c x D) :=
  checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) ∅ U.val
    (emptySpectatorHistory V p) hD hp

theorem lifted_density [NeZero D] (hD : 1 < D) (hp : 2 ≤ p) (z : gaussianGraphSamples G D p)
    (U : SpectProfile c x) (hu : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0) :
    let B := liftedInput c x hx hD hp z U
    B.PosSemidef ∧ B.trace = 1 := by
  have he : bornDefectRows (gaussianGraphRows z) ∅ (emptySpectatorHistory V p) = gaussianGraphRows z := by
    funext y i j
    simp [bornDefectRows]
  exact cbSigned_graph_density c x hx ∅ (emptySpectatorHistory V p) z U hD hp (by rw [he]; exact hu)

section Unnumbered

variable {I R : Type*} [Fintype I] [Fintype R] {k : ℕ}

def measuredRows (B : Matrix (I × R) (I × R) ℂ) (F : Matrix R R ℂ)
    (g : Sample (Fin k × I)) :=
  (deletionRowOutput (partialTraceRight B) g).trace.re⁻¹ • deletionRowOutput (readRight B F) g

theorem measuredRows_measurable {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → Matrix (I × R) (I × R) ℂ} {g : Ω → Sample (Fin k × I)}
    (hb : Measurable B) (hg : Measurable g) (F : Matrix R R ℂ) :
    Measurable fun q ↦ measuredRows (B q) F (g q) := by
  have he (i j) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hb)
  simp only [Function.comp_def] at he
  have hv (H : Matrix R R ℂ) : Measurable fun q ↦ readRight (B q) H := by
    apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [readRight_apply]
    fun_prop
  have ht : Measurable fun q ↦ partialTraceRight (B q) := by
    apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [partialTraceRight_apply]
    fun_prop
  have hm := output_measurable (hv F) hg
  have hm₀ := output_measurable ht hg
  have hz : Measurable fun q ↦ (deletionRowOutput (partialTraceRight (B q)) (g q)).trace.re := by
    have h (i j) := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm₀)
    simp only [Function.comp_def] at h
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact hz.inv.smul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))

end Unnumbered

abbrev RootTrial (c : Cut G) (x : V) (D p : ℕ) :=
  SpectRotation c x ∅ D p × gaussianGraphSiteSample G D p x

abbrev trialLaw (c : Cut G) (x : V) (D p : ℕ) :=
  (checkerboardMixedSpectatorHaarLaw c x ∅ D p).prod (gaussianGraphSiteLaw G D p x)

def trialRows (U : SpectProfile c x) (z : gaussianGraphSamples G D p)
    (q : RootTrial c x D p) (j : c.OtherSelectedEdge x → Direction D) :=
  measuredRows (checkerboardMixedRotatedChildBornMarginal c x hx ∅ (emptySpectatorHistory V p) q.1 z U)
    (indexedObservable j) (checkerboardFullSample c x hx q.2)

def trial (U U' : SpectProfile c x) (z : gaussianGraphSamples G D p) (q : RootTrial c x D p) :=
  ∑ j : c.OtherSelectedEdge x → Direction D, ∑ i : Fin (c.profile x).1 → Direction D,
    ‖((trialRows c x hx U z q j - trialRows c x hx U' z q j) *
      FrontierHaar.bathLift (p * D ^ (c.profile x).2) (numberedObservable i)).trace‖ ^ 2

private theorem norm_pair {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix (Fin n) (Fin n) ℂ} (ha : Measurable A) (hb : Measurable B)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    Measurable fun q ↦ ‖((A q - B q) * H).trace‖ ^ 2 := by
  have he (l r) := (measurable_pi_apply r).comp ((measurable_pi_apply l).comp ha)
  have he' (l r) := (measurable_pi_apply r).comp ((measurable_pi_apply l).comp hb)
  simp only [Function.comp_def] at he he'
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  fun_prop

theorem trialRows_measurable (T : SpectProfile c x) (j : c.OtherSelectedEdge x → Direction D) :
    Measurable fun q : gaussianGraphSamples G D p × RootTrial c x D p ↦
      trialRows c x hx T q.1 q.2 j := by
  have hW : Measurable (fun q : gaussianGraphSamples G D p × RootTrial c x D p ↦ (q.2.1, q.1)) :=
    measurable_snd.fst.prodMk measurable_fst
  have hg := (checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx).measurable
  have hL : Measurable (fun q : gaussianGraphSamples G D p × RootTrial c x D p ↦
      checkerboardFullSample c x hx q.2.2) := hg.comp measurable_snd.snd
  have hM := (measurable_mixed_born (D := D) c x hx ∅ (emptySpectatorHistory V p) T).comp hW
  simp only [Function.comp_def] at hM
  exact measuredRows_measurable (I := c.FreshEdge x → Fin D)
    (R := c.OtherSelectedEdge x → Fin D)
    (k := p * D ^ (c.profile x).2 * D ^ (c.profile x).1) hM hL (indexedObservable j)

theorem trial_measurable (U U' : SpectProfile c x) :
    Measurable fun q : gaussianGraphSamples G D p × RootTrial c x D p ↦
      trial c x hx U U' q.1 q.2 := by
  refine Finset.measurable_fun_sum _ fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ ?_
  exact norm_pair (trialRows_measurable (p := p) c x hx U j)
    (trialRows_measurable (p := p) c x hx U' j)
    (FrontierHaar.bathLift (p * D ^ (c.profile x).2) (numberedObservable i))

variable [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)

def numberTrial (q : RootTrial c x D p) :
    Draw (checkerboardMixedHaarList c x ∅ hD hp)
      (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) (InIndex c x D) :=
  (checkerboardBoundarySampleInv _ (checkerboardMixedHaarNumbering c x ∅ hD hp q.1),
    checkerboardFullSample c x hx q.2)

theorem numberTrial_preserving :
    MeasurePreserving (numberTrial c x hx hD hp) (trialLaw c x D p)
      (drawLaw (checkerboardMixedHaarList c x ∅ hD hp)
        (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) (InIndex c x D)) := by
  exact (checkerboardMixedHaarAdjointNumbering_measurePreserving c x ∅ hD hp).prod
    (checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx)

theorem trialRows_eq (U : SpectProfile c x) (z : gaussianGraphSamples G D p)
    (q : RootTrial c x D p) (j : c.OtherSelectedEdge x → Direction D) :
    trialRows c x hx U z q j =
      normalRows (checkerboardMixedHaarList c x ∅ hD hp) (liftedInput c x hx hD hp z U)
        (numberTrial c x hx hD hp q).1 (numberTrial c x hx hD hp q).2
        (checkerboardMixedWickDirection c x hx ∅ hD hp j) := by
  let h := emptySpectatorHistory V p
  have hs := checkerboardMixedRotatedBorn_freshMarginal_eq c x hx ∅ h hD hp q.1 z U
  have he := checkerboardMixedRotatedBorn_readRight_eq_coefficient c x hx ∅ h hD hp q.1 z U j
  dsimp only at he
  unfold trialRows measuredRows
  rw [hs]
  exact congrArg (fun M ↦ _ • deletionRowOutput M (checkerboardFullSample c x hx q.2)) he

theorem trial_eq (U U' : SpectProfile c x) (z : gaussianGraphSamples G D p)
    (q : RootTrial c x D p) :
    trial c x hx U U' z q = reading (checkerboardMixedHaarList c x ∅ hD hp)
      (p * D ^ (c.profile x).2) (c.profile x).1
      (liftedInput c x hx hD hp z U) (liftedInput c x hx hD hp z U') (numberTrial c x hx hD hp q) := by
  unfold trial reading rootSum
  refine Fintype.sum_equiv (checkerboardMixedWickDirection c x hx ∅ hD hp) _ _ fun j ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trialRows_eq c x hx hD hp, trialRows_eq c x hx hD hp]
  have h (n : ℕ) (X H : Matrix (Fin n) (Fin n) ℂ) :
      checkerboardRootHaarReadout X H 1 = (X * H).trace := by
    rw [checkerboardRootHaarReadout_eq_conjugated,
      show (1 : unitaryGroup (Fin n) ℂ).val = 1 from rfl, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [h]

theorem trial_integral (U U' : SpectProfile c x) (z : gaussianGraphSamples G D p) :
    let es := checkerboardMixedHaarList c x ∅ hD hp
    let a := p * D ^ (c.profile x).2
    let o := (c.profile x).1
    let B := liftedInput c x hx hD hp z
    (∫ q, trial c x hx U U' z q ∂trialLaw c x D p) =
      ∫ q, reading es a o (B U) (B U') q ∂drawLaw es (a * D ^ o) (InIndex c x D) := by
  intro es a o B
  let f := reading es a o (B U) (B U')
  have hm : Measurable f := root_measurable es (B U) (B U') measurable_fst measurable_snd measurable_const
  have hq := numberTrial_preserving c x hx hD hp
  have hi := integral_map hq.aemeasurable hm.aestronglyMeasurable
  rw [hq.map_eq] at hi
  exact (integral_congr_ae (ae_of_all _ fun q ↦ trial_eq c x hx hD hp U U' z q)).trans hi.symm

end PEPSProofs.LowCorner
