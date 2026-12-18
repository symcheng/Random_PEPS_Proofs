import PEPSProofs.CheckerboardSignedMoments

/-! Signed mixed graph estimate with integrability on every nonzero exterior. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open PEPSProofs.BiasConstant (AllMoments)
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

theorem cbSigned_rotated_density [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (Q : MixedSample c x H D p) :
    let T := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U
    T.PosSemidef ∧ T.trace = 1 := by
  intro T
  have hB := (cbSigned_graph_density c x hx H h z U hD hp hU).2
  have hT := checkerboardMixedRotatedBorn_freshMarginal_eq c x hx H h hD hp Q z U
  refine ⟨?_, ?_⟩
  · let d := c.fullDeletion x
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let R := bornDefectRows (gaussianGraphRows z) H h
    have hg : (d.groupedDensity R U.val S).PosSemidef :=
      (d.augmentedState_posSemidef R U.val S).submatrix _
    let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
    have hm : (M.2 U).PosSemidef := hg.mul_mul_conjTranspose_same _
    unfold T checkerboardMixedRotatedChildBornMarginal checkerboardChildMarginal
    exact (((hm.submatrix _).partialTraceRight).submatrix _).partialTraceRight
  rw [← Matrix.trace_partialTraceRight T]
  unfold T
  rw [hT, Matrix.trace_partialTraceRight]
  exact hB

variable {k : ℕ} [NeZero k] [NeZero D]

theorem cbSigned_graph_moments (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D))
    (hg : MeasurePreserving g (gaussianGraphSiteLaw G D p x) (law (Fin k × Fresh c x D))) :
    AllMoments ((checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)) (cbSigned_graph_numerator c x hx H h z U U' g) := by
  let X := MixedSample c x H D p
  let Y := gaussianGraphSiteSample G D p x
  let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
  have hf : Measurable (@Prod.fst X Y) := measurable_fst
  have hs : MeasurePreserving (@Prod.snd X Y) μ (gaussianGraphSiteLaw G D p x) :=
    measurePreserving_snd
  have hC := (cbSigned_graph_marginal_measurable c x hx H h z U).comp hf
  have hB := (cbSigned_graph_marginal_measurable c x hx H h z U').comp hf
  let T (S : ActiveSpectator c x) (q : X × Y) :=
    checkerboardMixedRotatedChildBornMarginal c x hx H h q.1 z S
  have h₁ (q : X × Y) : (T U q).PosSemidef ∧ (T U q).trace = 1 :=
    cbSigned_rotated_density c x hx H h z U hD hp hU q.1
  have h₂ (q : X × Y) : (T U' q).PosSemidef ∧ (T U' q).trace = 1 :=
    cbSigned_rotated_density c x hx H h z U' hD hp hU' q.1
  dsimp only [Function.comp_def] at hC hB
  have hG := hg.comp hs
  dsimp only [Function.comp_def] at hG
  have hh := cbSigned_cubic_sum_moments (Ω := X × Y) (I := Fresh c x D)
    (J := c.OtherSelectedEdge x → Fin D) hC hB h₁ h₂
    hG (fun j : c.OtherSelectedEdge x → Direction D ↦ indexedObservable j)
  dsimp only [X, Y, μ] at hh
  unfold cbSigned_graph_numerator
  dsimp only
  exact hh

theorem cbSigned_graph_integrable (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (hk : 4 < k) (hk₀ : 4 < p * D ^ (c.profile x).2 * D ^ (c.profile x).1)
    (g : gaussianGraphSiteSample G D p x → Sample (Fin k × Fresh c x D))
    (hg : MeasurePreserving g (gaussianGraphSiteLaw G D p x) (law (Fin k × Fresh c x D))) :
    Integrable (cbSigned_graph_score c x hx H h z U U' g) ((checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)) := by
  let d := c.fullDeletion x
  let K := checkerboardRootInputCoefficient c x hx (D := D)
  let T := bornDefectRows (gaussianGraphRows z) H h
  let M := K (d.cutState T U.val)
  let M₀ := K (d.cutState (gaussianGraphRows z) U.val)
  let M' := K (d.cutState T U'.val)
  let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
  have hs : MeasurePreserving (@Prod.snd (MixedSample c x H D p) (gaussianGraphSiteSample G D p x))
      μ (gaussianGraphSiteLaw G D p x) := measurePreserving_snd
  have hg₀ := checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx
  have hps (R : SiteRows G D p) (S : Finset V) : (K (d.cutState R S)).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef _ _)
  have hn := cbSigned_graph_moments c x hx H h z U U' hD hp hU hU' g hg
  have hi := cbSigned_probe_integrable (hg.comp hs) (hg₀.comp hs) hk hk₀ M M₀ M'
    (hps T U.val) (hps (gaussianGraphRows z) U.val) (hps T U'.val)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU₀)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU') hn
  simp only [Function.comp_apply] at hi
  exact hi

/-- The measured signed term at fixed exterior, with the selected slice
and the ordinary Gaussian trace on all physical blocks. -/
theorem cbSigned_measured (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (r : Fin p) (hk : 4 < D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let k₀ := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let g := checkerboardSliceSample c x hx (D := D) r
    let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
    let f := cbSigned_graph_score c x hx H h z U U' g
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    Integrable f μ ∧
      |∫ q, f q ∂μ| ≤ cbSigned_price es (D ^ (c.profile x).2 * D ^ (c.profile x).1) (partialTraceRight A) A * (373 / 100) *
        Real.sqrt (readoutGammaSecond (D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) * readoutGammaSecond k₀) := by
  intro k₀ g μ f es B A

  have hk₀ : 4 < k₀ := by
    unfold k₀
    rw [Nat.mul_assoc]
    exact lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  have hi := cbSigned_graph_integrable c x hx H h z U U' hD hp hU hU' hU₀ hk hk₀ g
    (checkerboardSliceSample_measurePreserving c x hx r)
  exact ⟨hi, cbSigned_graph_slice c x hx H h z U U' hD hp hU hU' hU₀ r hk.le hi⟩

/-- With an unmeasured root all three readouts use the full Gaussian site. -/
theorem cbSigned_unmeasured [NeZero p] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (hk : 4 < p * D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let k₀ := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let g := checkerboardFullSample c x hx (D := D) (p := p)
    let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
    let f := cbSigned_graph_score c x hx H h z U U' g
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    Integrable f μ ∧
      |∫ q, f q ∂μ| ≤ cbSigned_price es (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) (partialTraceRight A) A * (373 / 100) *
        Real.sqrt (readoutGammaSecond (p * D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) * readoutGammaSecond k₀) := by
  intro k₀ g μ f es B A

  have hi := cbSigned_graph_integrable c x hx H h z U U' hD hp hU hU' hU₀ hk hk g
    (checkerboardFullSample_measurePreserving c x hx)
  exact ⟨hi, cbSigned_graph_full c x hx H h z U U' hD hp hU hU' hU₀ hk.le hi⟩

end PEPSProofs.ReadoutBorn
