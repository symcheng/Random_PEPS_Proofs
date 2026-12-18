import PEPSProofs.CheckerboardSignedInverseMass
import PEPSProofs.CheckerboardMixedSpectatorFreshMarginal

/-! The actual mixed spectator numerator in the signed root estimate. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (Direction)
open FrontierParseval (readRight)
open FrontierHaar (BoundarySample)

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev Fresh (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev ActiveSpectator (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}
private abbrev MixedSample (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : (c.fullDeletion x).AugmentedSite (checkerboardSpectatorCut c x).selectedEndpoints) →
    checkerboardMixedSpectatorUnitary c x H D p v

local instance (c : Cut G) (x : V) : DecidableEq (Fresh c x D) := Classical.decEq _
local instance (c : Cut G) (x : V) : Fintype (c.OtherSelectedEdge x → Direction D) :=
  Fintype.ofFinite _

variable (c : Cut G) (x : V) (hx : x ∉ c.removed)
  (H : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) (U U' : ActiveSpectator c x)

def cbSigned_graph_numerator {k : ℕ} [NeZero k]
    (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D))
    (q : MixedSample c x H D p × gaussianGraphSiteSample G D p x) : ℝ :=
  let T := checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z
  let D₁ := T U - T U'
  (∑ j : c.OtherSelectedEdge x → Direction D, cbSigned_cubic (partialTraceRight D₁)
    (readRight D₁ (indexedObservable j)) (readRight (T U') (indexedObservable j)) (g q.2)).re

variable {k : ℕ} [NeZero k]

theorem cbSigned_graph_numbering [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D)) :
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    let W := checkerboardBoundarySampleInv es ∘ checkerboardMixedHaarNumbering c x H hD hp
    ∀ q, cbSigned_graph_numerator c x hx H h z U U' g q =
      cbSigned_numerator es (partialTraceRight A) A (B U') (W q.1) (g q.2) := by
  intro es B A W q
  let E := checkerboardMixedWickDirection c x hx H hD hp
  let T := checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z
  have hT (S : ActiveSpectator c x) : partialTraceRight (T S) = partialTraceRight (B S) :=
    checkerboardMixedRotatedBorn_freshMarginal_eq c x hx H h hD hp q.1 z S
  have hd : partialTraceRight (T U - T U') = partialTraceRight A := by
    have aux (S : ActiveSpectator c x) (i j : Fresh c x D) :=
      congrArg (fun M : Matrix (Fresh c x D) (Fresh c x D) ℂ ↦ M i j) (hT S)
    ext i j
    simpa only [A, partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
      using congrArg₂ (· - ·) (aux U i j) (aux U' i j)
  unfold cbSigned_graph_numerator cbSigned_numerator
  dsimp only
  refine congrArg Complex.re (Eq.trans ?_ (E.sum_comp (fun a ↦ cbSigned_cubic (partialTraceRight A)
    (checkerboardSpectatorCoefficient es A (W q.1) a)
    (checkerboardSpectatorCoefficient es (B U') (W q.1) a) (g q.2))))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hd]
  exact congrArg₂ (fun X Y ↦ cbSigned_cubic (partialTraceRight A) X Y (g q.2))
    (checkerboardMixedRotatedBorn_readRight_difference c x hx H h hD hp q.1 z U U' j)
    (checkerboardMixedRotatedBorn_readRight_eq_coefficient c x hx H h hD hp q.1 z U' j)

omit [NeZero k] in
theorem cbSigned_graph_marginal_measurable :
    Measurable (fun Q ↦ checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U) := by
  have hM := (measurable_pi_apply U).comp (measurable_snd.comp
    ((measurable_checkerboardMixedRotatedCavityArrays (D := D) c x hx H h).comp
      (measurable_id.prodMk (measurable_const (a := z)))))
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [checkerboardMixedRotatedChildBornMarginal, checkerboardChildMarginal,
    partialTraceRight_apply, Matrix.submatrix_apply]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hM)

theorem cbSigned_family_measurable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {g : Ω → Sample (Fin k × I)} (hg : Measurable g)
    {A B : Ω → Matrix (I × J) (I × J) ℂ} (hA : Measurable A) (hB : Measurable B)
    (F : Matrix J J ℂ) :
    Measurable (fun ω ↦ cbSigned_cubic (partialTraceRight (A ω))
      (readRight (A ω) F) (readRight (B ω) F) (g ω)) := by
  have hentry {M : Ω → Matrix (I × J) (I × J) ℂ} (hm : Measurable M) (i j) :
      Measurable (fun ω ↦ M ω i j) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hm)
  have ha := hentry hA
  have hb := hentry hB
  have hc (i : Fin k × I) : Measurable (fun ω ↦ coordinate i (g ω)) := by
    have h : Measurable (fun x : Sample (Fin k × I) ↦ coordinate i x) := by
      simp only [coordinate_apply]
      fun_prop
    exact h.comp hg
  simp only [cbSigned_cubic, Matrix.tracelessPart, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, deletionRowOutput, deletionGaussianRows,
    Matrix.conjTranspose_apply, partialTraceRight_apply, FrontierParseval.readRight_apply]
  fun_prop

theorem cbSigned_family_sum_measurable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {g : Ω → Sample (Fin k × I)} (hg : Measurable g)
    {C B : Ω → Matrix (I × J) (I × J) ℂ} (hC : Measurable C) (hB : Measurable B)
    {L : Type*} [Fintype L] (F : L → Matrix J J ℂ) :
    Measurable (fun ω ↦ (∑ j, cbSigned_cubic (partialTraceRight (C ω - B ω))
      (readRight (C ω - B ω) (F j)) (readRight (B ω) (F j)) (g ω)).re) := by
  have hm : Measurable (fun q ↦ C q - B q) := by
    apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hC)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))
  exact Complex.continuous_re.measurable.comp
    (Finset.measurable_fun_sum _ fun j _ ↦ cbSigned_family_measurable hg hm hB (F j))

theorem cbSigned_graph_measurable (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D)) (hg : Measurable g) :
    Measurable (cbSigned_graph_numerator c x hx H h z U U' g) := by
  let X := MixedSample c x H D p
  let Y := gaussianGraphSiteSample G D p x
  have hf : Measurable (@Prod.fst X Y) := measurable_fst
  have hs : Measurable (@Prod.snd X Y) := measurable_snd
  have hC := (cbSigned_graph_marginal_measurable c x hx H h z U).comp hf
  have hB := (cbSigned_graph_marginal_measurable c x hx H h z U').comp hf
  have hh := cbSigned_family_sum_measurable (Ω := X × Y) (I := Fresh c x D)
    (J := c.OtherSelectedEdge x → Fin D) (hg.comp hs) hC hB
    (fun j : c.OtherSelectedEdge x → Direction D ↦ indexedObservable j)
  dsimp only [Function.comp_apply, X, Y] at hh
  unfold cbSigned_graph_numerator
  dsimp only
  exact hh

omit [NeZero k] in
theorem cbSigned_graph_density [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0) :
    let B := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp
    B.PosSemidef ∧ B.trace = 1 := by
  intro B
  obtain ⟨hb, ht⟩ := checkerboardNumberedMixedBornMarginal_properties c x hx (gaussianGraphRows z)
    H U.val h hD hp
  have h₁ := ht.trans ((c.fullDeletion x).augmentedState_trace
    (bornDefectRows (gaussianGraphRows z) H h) U.val _ U.property hU)
  constructor
  · convert hb using 2
  · convert h₁ using 2

def cbSigned_graph_score (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D))
    (q : MixedSample c x H D p × gaussianGraphSiteSample G D p x) : ℝ :=
  let d := c.fullDeletion x
  let K := checkerboardRootInputCoefficient c x hx (D := D)
  let T := bornDefectRows (gaussianGraphRows z) H h
  let M := K (d.cutState T U.val)
  let M₀ := K (d.cutState (gaussianGraphRows z) U.val)
  let M' := K (d.cutState T U'.val)
  let g₀ := checkerboardFullSample c x hx (D := D) (p := p)
  cbSigned_graph_numerator c x hx H h z U U' g q /
    (gaussianProbeTrace M (g q.2) * gaussianProbeTrace M₀ (g₀ q.2) * gaussianProbeTrace M' (g q.2))

theorem cbSigned_graph_ref [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    {a b : ℕ} (hk : 0 < a * b) (g : Sample (Fin (a * b) × Fresh c x D)) :
    let B := checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H U.val h hD hp
    let T := bornDefectRows (gaussianGraphRows z) H h
    gaussianProbeTrace (checkerboardRootInputCoefficient c x hx ((c.fullDeletion x).cutState T U.val)) g =
      (deletionRowOutput (partialTraceRight B) g).trace.re := by
  intro B T
  rw [checkerboardBath_readout_eq_gaussianProbeTrace hk, checkerboardRootInputCoefficient]
  exact congrArg (fun M ↦ gaussianProbeTrace Mᵀ g)
    (checkerboardBorn_freshMarginal_eq_cutState c x hx (gaussianGraphRows z) H h hD hp U)

end PEPSProofs.ReadoutBorn
