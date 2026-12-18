import PEPSProofs.CheckerboardSignedMixedSample
import PEPSProofs.CheckerboardRootHaarSpectatorTrace
import PEPSProofs.CheckerboardDeletionSquares

/-! Simultaneous transport of the signed term and projected energy to the original graph. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierHaar CheckerboardStar
open FrontierTracelessBasis (Direction)
open FrontierParseval (readRight)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) {p : ℕ} (h : H → Fin p)
  (z : gaussianGraphSamples G 6 p)

private abbrev Spect (c : Cut G) (x : V) :=
  {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}

variable (U U' : Spect c x)

open scoped Classical

variable (Q : cbSignedMixed c x H p)

theorem cbSigned_grouped_trace (A : SiteRows G 6 p) :
    let S := (checkerboardSpectatorCut c x).selectedEndpoints
    let d := c.fullDeletion x
    let e := d.augmentedRegisterEquiv (D := 6) (p := p) S
    partialTraceRight ((d.groupedDensity A U.val S).submatrix e e) = d.cutState A U.val := by
  intro S d e
  rw [Cut.groupedDensity, Matrix.submatrix_submatrix]
  have he : e.symm ∘ e = id := funext fun q ↦ e.symm_apply_apply q
  rw [he, Matrix.submatrix_id_id]
  exact d.partialTrace_augmentedState A U.val S U.property

theorem cbSigned_transport :
    ∃ R : gaussianGraphSamples G 6 p → gaussianGraphSamples G 6 p,
      MeasurePreserving R (gaussianGraphLaw G 6 p) (gaussianGraphLaw G 6 p) ∧
      ∀ (z : gaussianGraphSamples G 6 p) (U : Spect c x),
        bornTiltWeight (gaussianGraphRows (R z)) H (U.val \ (c.fullDeletion x).removed) h =
          bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h ∧
        checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows (R z)) H h) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows (R z)) U.val) := by
  obtain ⟨R, hR, _, hState⟩ := checkerboardMixedSpectatorJointRotation_cutTraces c x hx H h Q
  refine ⟨R, hR, fun z U ↦ ?_⟩
  have ht := hState U.val U.property z
  dsimp only at ht
  let d := c.fullDeletion x
  let S := (checkerboardSpectatorCut c x).selectedEndpoints
  let M := checkerboardMixedRotatedCavityArrays c x hx H h (Q, z)
  have hb : M.2 U = d.groupedDensity (bornDefectRows (gaussianGraphRows (R z)) H h) U.val S :=
    ht.2.2.2.symm
  have ha : M.1 U = d.groupedDensity (gaussianGraphRows (R z)) U.val S := ht.2.2.1.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio (by decide : 6 ≠ 0) d,
      partialContraction_ratio_eq_cutGram_trace_ratio (by decide : 6 ≠ 0) d, ht.1, ht.2.1]
  · dsimp only [checkerboardMixedRotatedChildBornMarginal]
    rw [hb, cbSigned_grouped_trace c x U]
  · dsimp only [checkerboardMixedRotatedReferenceMarginal]
    rw [ha, cbSigned_grouped_trace c x U]

def cbSigned_energy : ℝ :=
  let T := checkerboardMixedRotatedChildBornMarginal c x hx H h Q z
  bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h *
    ∑ j : c.OtherSelectedEdge x → Direction 6,
      frobeniusNormSq (readRight (T U - T U') (indexedObservable j))

theorem cbSigned_energy_transport (y : gaussianGraphSamples G 6 p)
    (hr : ∀ U : Spect c x, bornTiltWeight (gaussianGraphRows y) H (U.val \ (c.fullDeletion x).removed) h =
          bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h ∧
        checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows y) H h) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows y) U.val)) :
    cbSigned_energy c x hx H h z U U' Q = checkerboardInputScore c x hx H U.val U'.val true h y := by
  simp only [cbSigned_energy, checkerboardInputScore, checkerboardInputEnergy, ite_true]
  rw [(hr U).1, checkerboardChildMarginal_sub, (hr U).2.1, (hr U').2.1]
  unfold frobeniusNormSq
  congr! 6

theorem cbSigned_energy_measurable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {A B : Ω → Matrix (I × J) (I × J) ℂ} (hA : Measurable A) (hB : Measurable B)
    (F : Matrix J J ℂ) :
    Measurable fun p ↦ frobeniusNormSq (readRight (A p - B p) F) := by
  simp only [frobeniusNormSq, Matrix.frobenius_norm_sq_eq_sum, FrontierParseval.readRight_apply,
    Matrix.sub_apply]
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun l _ ↦ ?_
  refine Measurable.pow_const (Measurable.norm ?_) _
  refine Finset.measurable_fun_sum _ fun r _ ↦ Finset.measurable_fun_sum _ fun s _ ↦ ?_
  have hm {C : Ω → Matrix (I × J) (I × J) ℂ} (hc : Measurable C) :
      Measurable fun p ↦ C p (i, r) (l, s) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hc)
  exact ((hm hA).sub (hm hB)).mul_const _

theorem cbSigned_project_measurable :
    Measurable (fun p : cbSignedMixed c x H p × gaussianGraphSamples G 6 p ↦
      cbSigned_energy c x hx H h p.2 U U' p.1) := by
  dsimp only [cbSigned_energy]
  refine Measurable.mul ((measurable_gaussianGraph_bornTiltWeight H _ h).comp measurable_snd) ?_
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact cbSigned_energy_measurable (cbSigned_joint_born c x hx H h U)
    (cbSigned_joint_born c x hx H h U') _

theorem cbSigned_cross_transport [NeZero p] (hu : x ∈ U.val) (hb : x ∈ U'.val)
    (y : gaussianGraphSamples G 6 p)
    (hr : ∀ U : Spect c x, bornTiltWeight (gaussianGraphRows y) H (U.val \ (c.fullDeletion x).removed) h =
          bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h ∧
        checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows y) H h) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows y) U.val)) :
    cbSigned_joint c x hx H h z U U' (Q, y x) = checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h y := by
  unfold checkerboardLocalScore
  rw [checkerboard_cross_graph c x hx _ _ _ _ _ hb]
  rw [(hr U).1, ← (c.contactCoordinateEquiv x hx).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases hm : x ∈ H
  · simp only [cbSigned_joint, dite_eq_left hm, cbSigned_draw, cbSigned_rect, (hr U).2.1,
      (hr U').2.1, (hr U).2.2, checkerboardGraphSignedTerm_eq_sliceSample c x hx H U.val h hm hu]
  · simp only [cbSigned_joint, dite_eq_right hm, cbSigned_draw, cbSigned_rect, (hr U).2.1,
      (hr U').2.1, (hr U).2.2, checkerboardGraphSignedTerm_eq_fullSample c x hx H U.val h hm hu]

theorem cbSigned_cross_resample [NeZero p] (hu : x ∈ U.val) (hb : x ∈ U'.val)
    (y : gaussianGraphSamples G 6 p)
    (hr : ∀ U : Spect c x, bornTiltWeight (gaussianGraphRows y) H (U.val \ (c.fullDeletion x).removed) h =
          bornTiltWeight (gaussianGraphRows z) H (U.val \ (c.fullDeletion x).removed) h ∧
        checkerboardMixedRotatedChildBornMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (bornDefectRows (gaussianGraphRows y) H h) U.val) ∧
        checkerboardMixedRotatedReferenceMarginal c x hx H h Q z U =
          checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState
        (gaussianGraphRows y) U.val)) (u : gaussianGraphSiteSample G 6 p x) :
    cbSigned_joint c x hx H h z U U' (Q, u) = checkerboardLocalScore 6 c x hx H U.val U'.val p cbCross h (cbWardReplace x y u) := by
  conv_lhs => rw [← cbWard_replace_root x y u]
  apply cbSigned_cross_transport c x hx H h z U U' Q hu hb
  intro B
  refine ⟨(cbWard_replace_born c x H B.val h y u).trans (hr B).1, (hr B).2.1.trans ?_,
    (hr B).2.2.trans ?_⟩
  · exact (checkerboardChildMarginal_congr_off_root c x hx _ _ B.val
      (cbWard_replace_defect x H h y u)).symm
  · symm
    apply checkerboardChildMarginal_congr_off_root
    intro v hv
    funext t j
    simp only [gaussianGraphRows, cbWard_replace_off x y u v hv]

end PEPSProofs.ReadoutBorn
