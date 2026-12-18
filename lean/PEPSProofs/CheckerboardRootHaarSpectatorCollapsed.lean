import PEPSProofs.CheckerboardRootHaarSpectatorAverage

/-! The measured signed term after averaging the retained root probes,
with all spectator rotations applied to the same actual cavity. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Matrix
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (Direction numberedObservable)
open FrontierParseval (readRight)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev SpectatorSites (c : Cut G) (x : V) := (checkerboardSpectatorCut c x).selectedEndpoints
private abbrev SpectatorActivity (c : Cut G) (x : V) := {U : Finset V // SpectatorSites c x ⊆ U}
private abbrev MixedParameter (c : Cut G) (x : V) (H : Finset V) (D p : ℕ) :=
  (v : (c.fullDeletion x).AugmentedSite (SpectatorSites c x)) →
    checkerboardMixedSpectatorUnitary c x H D p v
private abbrev RetainedRows (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1

set_option maxHeartbeats 2000000 in
/-- For a fixed mixed spectator parameter, one and the same rotation of
the graph Gaussian draw represents every root Haar probe. -/
theorem checkerboardWeightedRootSpectatorSignedTerm_eq_rootAction [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : SpectatorActivity c x) (hxU : x ∈ U.val)
    (Q : MixedParameter c x H D p) :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      (∀ z, R z x = z x) ∧
      ∀ (z : gaussianGraphSamples G D p) (W : unitaryGroup (Fin (RetainedRows c x D)) ℂ)
        (q : c.ContactCoordinate x D),
        checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' q ((W, Q), z) =
          checkerboardWeightedGraphSignedTerm c x hx H h U U' q
            (checkerboardGraphRootHaarAction c x hx (h ⟨x, hxH⟩) W (R z)) := by
  let d := c.fullDeletion x
  let S := SpectatorSites c x
  let s := h ⟨x, hxH⟩
  obtain ⟨R, hR, hRoot, hState⟩ := checkerboardMixedSpectatorJointRotation_cutTraces c x hx H h Q
  refine ⟨R, hR, hRoot, ?_⟩
  intro z W q
  let y := checkerboardGraphRootHaarAction c x hx s W (R z)
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  let F := checkerboardGraphMeasuredSignedFunctional c x hx s U U' U q
  let A := gaussianGraphRows z
  let Aᵣ := gaussianGraphRows (R z)
  let A₁ := gaussianGraphRows y
  let B₁ := bornDefectRows A₁ H h
  have hWeightR : bornTiltWeight Aᵣ H (U.val \ d.removed) h =
      bornTiltWeight A H (U.val \ d.removed) h := by
    have hCut := hState U.val U.property z
    dsimp only at hCut
    rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d, hCut.1, hCut.2.1]
  have hWeight : bornTiltWeight A₁ H (U.val \ d.removed) h =
      bornTiltWeight A H (U.val \ d.removed) h :=
    (checkerboardGraphRootHaarAction_exteriorWeight c x hx s W (R z) (NeZero.ne D) H U.val h).trans hWeightR
  have hAt : y x = checkerboardRootSliceAction c x hx s (star W) (z x) := by
    have hSite : y x = checkerboardRootSliceAction c x hx s (star W) (R z x) :=
      splitFreshVertex_symm_root x _
    rw [hSite, hRoot z]
  have hGrouped (U₀ : SpectatorActivity c x) :
      d.groupedDensity A₁ U₀.val S = M.1 U₀ ∧ d.groupedDensity B₁ U₀.val S = M.2 U₀ := by
    have hG := checkerboardGraphRootHaarAction_groupedDensities c x hx s W (R z) H U₀.val S h
    have hChanged := hState U₀.val U₀.property z
    exact ⟨hG.1.trans hChanged.2.2.1, hG.2.trans hChanged.2.2.2⟩
  have hTerm := checkerboardGraphMeasuredSignedFunctional_eq_actual c x hx H h hxH U U' U hxU q y
  dsimp only [checkerboardSpectatorOriginalFunctional] at hTerm
  have hA : (fun U₀ : SpectatorActivity c x ↦ d.groupedDensity A₁ U₀.val S) = M.1 :=
    funext fun U₀ ↦ (hGrouped U₀).1
  have hB : (fun U₀ : SpectatorActivity c x ↦ d.groupedDensity B₁ U₀.val S) = M.2 :=
    funext fun U₀ ↦ (hGrouped U₀).2
  have hEval : F (checkerboardRootSliceAction c x hx s (star W) (z x)) M.1 M.2 =
      F (y x) (fun U₀ ↦ d.groupedDensity A₁ U₀.val S) (fun U₀ ↦ d.groupedDensity B₁ U₀.val S) :=
    (congrArg (fun t ↦ F t M.1 M.2) hAt.symm).trans (congrArg₂ (F (y x)) hA.symm hB.symm)
  exact congrArg₂ (· * ·) hWeight.symm (hEval.trans hTerm)

/-- Root-averaged signed summand for one fixed spectator probe on the
actual measured cut. The three scalar normalizers still use the same
Gaussian draw. -/
def checkerboardCenteredGraphSignedProbe [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U U' : Finset V) (h : H → Fin p) (s : Fin p) (z : gaussianGraphSamples G D p)
    (j : c.OtherSelectedEdge x → Direction D) : ℝ :=
  let d := c.fullDeletion x
  let o := (c.profile x).1
  let a := D ^ (c.profile x).2
  let k := a * D ^ o
  let A := gaussianGraphRows z
  let B := bornDefectRows A H h
  let T := checkerboardChildMarginal c x hx (d.cutState B U)
  let T' := checkerboardChildMarginal c x hx (d.cutState B U')
  let T₀ := checkerboardChildMarginal c x hx (d.cutState A U)
  let g := checkerboardSliceSample c x hx s (z x)
  let g₀ := checkerboardFullSample c x hx (z x)
  let X := deletionRowOutput (readRight (T - T') (indexedObservable j)) g
  let Y := deletionRowOutput (readRight T' (indexedObservable j)) g
  let e := (deletionRowOutput (partialTraceRight (T - T')) g).trace
  let r := (deletionRowOutput (partialTraceRight T) g).trace.re
  let r' := (deletionRowOutput (partialTraceRight T') g).trace.re
  let r₀ := (deletionRowOutput (partialTraceRight T₀) g₀).trace.re
  let w := bornTiltWeight A H (U \ d.removed) h
  w * (((a : ℝ) * ((D ^ 2 - 1 : ℕ) : ℝ) ^ o / ((k : ℝ) ^ 2 - 1)) *
    (e * (Matrix.tracelessPart X * Matrix.tracelessPart Y).trace).re) / (r * r₀ * r')

set_option maxHeartbeats 1500000 in
private theorem checkerboardWeightedGraphSignedTerm_root_haar_sum [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : SpectatorActivity c x) (hxU : x ∈ U.val)
    (ho : 0 < (c.profile x).1) (hk : 1 < RetainedRows c x D)
    (z : gaussianGraphSamples G D p) (j : c.OtherSelectedEdge x → Direction D) :
    let s := h ⟨x, hxH⟩
    let f (W : unitaryGroup (Fin (RetainedRows c x D)) ℂ) :=
      ∑ i : Fin (c.profile x).1 → Direction D, checkerboardWeightedGraphSignedTerm c x hx H h U U' (i, j)
        (checkerboardGraphRootHaarAction c x hx s W z)
    Integrable f (unitaryHaar (Fin (RetainedRows c x D))) ∧
      (∫ W, f W ∂unitaryHaar (Fin (RetainedRows c x D))) =
        checkerboardCenteredGraphSignedProbe c x hx H U.val U'.val h s z j := by
  intro s f
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  let B := bornDefectRows A H h
  let T := checkerboardChildMarginal c x hx (d.cutState B U.val)
  let T' := checkerboardChildMarginal c x hx (d.cutState B U'.val)
  let T₀ := checkerboardChildMarginal c x hx (d.cutState A U.val)
  let g := checkerboardSliceSample c x hx s (z x)
  let g₀ := checkerboardFullSample c x hx (z x)
  let w := bornTiltWeight A H (U.val \ d.removed) h
  have hf : f = fun W ↦ w * ∑ i : Fin (c.profile x).1 → Direction D,
      checkerboardRootHaarRectangularTerm g g₀ T T' T₀ (numberedObservable i) (indexedObservable j) W := by
    funext W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact checkerboardGraphRootHaarAction_weighted_signed c x hx H U.val U'.val h hxH hxU z W (i, j)
  have hw := checkerboardExteriorBornWeight_eq c x (NeZero.ne D) H U.val h z
  have hAvg := checkerboardRootHaar_actual_cut_signed_sum c x hx H U.val U'.val h hxH ho hk z j
  dsimp only at hAvg
  rw [← hw] at hAvg
  rw [hf]
  simpa only [checkerboardRootHaarRectangularTerm, checkerboardCenteredGraphSignedProbe] using hAvg

/-- At fixed mixed spectator rotations, averaging all retained root Haar
probes gives the actual centered Wick expression on the same rotated
graph draw, for every spectator probe. -/
theorem checkerboardRootSpectator_weighted_signed_fixed_spectator_average [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : SpectatorActivity c x) (hxU : x ∈ U.val)
    (ho : 0 < (c.profile x).1) (hk : 1 < RetainedRows c x D)
    (Q : MixedParameter c x H D p) :
    ∃ R : gaussianGraphSamples G D p → gaussianGraphSamples G D p,
      MeasurePreserving R (gaussianGraphLaw G D p) (gaussianGraphLaw G D p) ∧
      (∀ z, R z x = z x) ∧
      ∀ (z : gaussianGraphSamples G D p) (j : c.OtherSelectedEdge x → Direction D),
        let f (W : unitaryGroup (Fin (RetainedRows c x D)) ℂ) :=
          ∑ i : Fin (c.profile x).1 → Direction D,
            checkerboardWeightedRootSpectatorSignedTerm c x hx H h (h ⟨x, hxH⟩) U U' (i, j) ((W, Q), z)
        Integrable f (unitaryHaar (Fin (RetainedRows c x D))) ∧
          (∫ W, f W ∂unitaryHaar (Fin (RetainedRows c x D))) =
            checkerboardCenteredGraphSignedProbe c x hx H U.val U'.val h (h ⟨x, hxH⟩) (R z) j := by
  obtain ⟨R, hR, hRoot, hEq⟩ := checkerboardWeightedRootSpectatorSignedTerm_eq_rootAction
    c x hx H h hxH U U' hxU Q
  refine ⟨R, hR, hRoot, ?_⟩
  intro z j f
  have hf : f = fun W ↦ ∑ i : Fin (c.profile x).1 → Direction D,
      checkerboardWeightedGraphSignedTerm c x hx H h U U' (i, j)
        (checkerboardGraphRootHaarAction c x hx (h ⟨x, hxH⟩) W (R z)) := by
    funext W
    exact Finset.sum_congr rfl fun i _ ↦ hEq z W (i, j)
  rw [hf]
  exact checkerboardWeightedGraphSignedTerm_root_haar_sum c x hx H h hxH U U' hxU ho hk (R z) j

end PEPSProofs.ReadoutBorn
