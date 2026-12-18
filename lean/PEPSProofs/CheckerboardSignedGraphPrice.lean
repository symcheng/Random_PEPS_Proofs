import PEPSProofs.CheckerboardSignedGraphNumerator

/-! Fixed exterior signed price including both physical and spectator averages. -/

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
local instance (c : Cut G) (x : V) : DecidableEq (Fresh c x D) := Classical.decEq _

variable (c : Cut G) (x : V) (hx : x ∉ c.removed)
  (H : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) (U U' : ActiveSpectator c x)

set_option maxHeartbeats 900000 in
theorem cbSigned_graph_bound [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    {a b l : ℕ} [NeZero (a * b)] (hk : 4 ≤ a * b)
    (hk₀ : 2 < p * D ^ (c.profile x).2 * D ^ (c.profile x).1) (r : Fin l)
    (g : gaussianGraphSiteSample G D p x → Sample (Fin (a * b) × Fresh c x D))
    (hg : MeasurePreserving g (gaussianGraphSiteLaw G D p x) (law (Fin (a * b) × Fresh c x D))) :
    let k₀ := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let d := c.fullDeletion x
    let K := checkerboardRootInputCoefficient c x hx (D := D)
    let T := bornDefectRows (gaussianGraphRows z) H h
    let M := K (d.cutState T U.val)
    let M₀ := K (d.cutState (gaussianGraphRows z) U.val)
    let M' := K (d.cutState T U'.val)
    let g₀ := checkerboardFullSample c x hx (D := D) (p := p)
    CbSignedRay (gaussianGraphSiteLaw G D p x) r g (gaussianProbeTrace M ∘ g)
      (gaussianProbeTrace M₀ ∘ g₀) (gaussianProbeTrace M' ∘ g) →
    let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
    let f := cbSigned_graph_score c x hx H h z U U' g
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    Integrable f μ →
      |∫ q, f q ∂μ| ≤ cbSigned_price es (a * b) (partialTraceRight A) A * (373 / 100) *
        Real.sqrt (readoutGammaSecond (a * b : ℕ) * readoutGammaSecond k₀) := by
  intro k₀ d K T M M₀ M' g₀ hRay μ f es B A hi
  have hps (R : SiteRows G D p) (S : Finset V) : (K (d.cutState R S)).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef _ _)
  obtain ⟨hB, ht⟩ := cbSigned_graph_density c x hx H h z U hD hp hU
  obtain ⟨hB', ht'⟩ := cbSigned_graph_density c x hx H h z U' hD hp hU'
  have hA : (partialTraceRight A).IsHermitian :=
    Matrix.partialTraceRight_isHermitian (hB.isHermitian.sub hB'.isHermitian)
  have htr : A.trace = 0 := by
    unfold A B
    rw [trace_sub, ht, ht', sub_self]
  have hW := checkerboardMixedHaarAdjointNumbering_measurePreserving c x H hD hp
  have hg₀ := checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx
  have hRef := cbSigned_graph_ref c x hx H h z U' hD hp (show 0 < a * b by omega)
  have hmn := cbSigned_graph_measurable c x hx H h z U U' g hg.measurable
  have hn := cbSigned_graph_numbering c x hx H h z U U' hD hp g
  exact cbSigned_probe_bound es hW hg hg₀ hk hk₀ M M₀ M'
    (hps T U.val) (hps _ U.val) (hps T U'.val)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU₀)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU')
    r hRay A (B U') hA htr hB' ht' (fun ω ↦ hRef (g ω)) hmn hn hi

theorem cbSigned_graph_slice [NeZero D] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (r : Fin p) (hk : 4 ≤ D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let k₀ := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let g := checkerboardSliceSample c x hx (D := D) r
    let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
    let f := cbSigned_graph_score c x hx H h z U U' g
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    Integrable f μ →
      |∫ q, f q ∂μ| ≤ cbSigned_price es (D ^ (c.profile x).2 * D ^ (c.profile x).1) (partialTraceRight A) A * (373 / 100) *
        Real.sqrt (readoutGammaSecond (D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) * readoutGammaSecond k₀) := by
  intro k₀ g
  have hk₀ : 2 < k₀ := by
    unfold k₀
    rw [Nat.mul_assoc]
    exact lt_of_lt_of_le (by omega : 2 < D ^ (c.profile x).2 * D ^ (c.profile x).1)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  exact cbSigned_graph_bound c x hx H h z U U' hD hp hU hU' hU₀ hk hk₀ r g
    (checkerboardSliceSample_measurePreserving c x hx r)
    (cbSigned_slice_ray c x hx r _ _ _ _ _ hU hU₀ hU')

theorem cbSigned_graph_full [NeZero D] [NeZero p] (hD : 1 < D) (hp : 2 ≤ p)
    (hU : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U.val).trace ≠ 0)
    (hU' : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U'.val).trace ≠ 0)
    (hU₀ : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U.val).trace ≠ 0)
    (hk : 4 ≤ p * D ^ (c.profile x).2 * D ^ (c.profile x).1) :
    let k₀ := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    let g := checkerboardFullSample c x hx (D := D) (p := p)
    let μ := (checkerboardMixedSpectatorHaarLaw c x H D p).prod (gaussianGraphSiteLaw G D p x)
    let f := cbSigned_graph_score c x hx H h z U U' g
    let es := checkerboardMixedHaarList c x H hD hp
    let B (S : ActiveSpectator c x) :=
      checkerboardNumberedMixedBornMarginal c x hx (gaussianGraphRows z) H S.val h hD hp
    let A := B U - B U'
    Integrable f μ →
      |∫ q, f q ∂μ| ≤ cbSigned_price es (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) (partialTraceRight A) A * (373 / 100) *
        Real.sqrt (readoutGammaSecond (p * D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) * readoutGammaSecond k₀) := by
  intro k₀ g
  have hg := checkerboardFullSample_measurePreserving (D := D) (p := p) c x hx
  refine cbSigned_graph_bound c x hx H h z U U' hD hp hU hU' hU₀ hk (by omega)
    (0 : Fin 1) g hg ?_
  let d := c.fullDeletion x
  let K := checkerboardRootInputCoefficient c x hx (D := D)
  let T := bornDefectRows (gaussianGraphRows z) H h
  have hps (R : SiteRows G D p) (S : Finset V) : (K (d.cutState R S)).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _ (d.cutState_posSemidef _ _)
  exact cbSigned_full_ray hg _ _ _ (hps T U.val) (hps (gaussianGraphRows z) U.val) (hps T U'.val)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU₀)
    (checkerboardRootInputCoefficient_trace c x hx _ _ hU')

end PEPSProofs.ReadoutBorn
