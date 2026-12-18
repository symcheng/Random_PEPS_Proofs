import PEPSProofs.AmplitudeFinitePowersRawEnergy
import PEPSProofs.AmplitudeFinitePowersInsertion

/-! The switched second moment is the mean squared increment when the missing vertex is inserted. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D]
variable {U : Finset V} {v : V}

def cavityP (U : Finset V) (v : V) (x : gaussianGraphSamples G D 1) :=
  purity (gaussianGraphCavityState (gaussianGraphRows x) U v)

omit [NeZero D] in
theorem partition_fresh (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    partition U ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      partition U ((gaussianGraphSplit G D 1 v).symm (r, 0)) := by
  refine congrArg (fun M : SiteOperators G D ↦
    (doubleContraction M).re / (D : ℝ) ^ Fintype.card (Edge G))
    (show activityOperators (gaussianGraphRows ((gaussianGraphSplit G D 1 v).symm (r, a))) U =
      activityOperators (gaussianGraphRows ((gaussianGraphSplit G D 1 v).symm (r, 0))) U from ?_)
  funext w
  by_cases hw : w = v
  · simp [activityOperators, hw, hv]
  · have he (b : gaussianGraphSiteSample G D 1 v) :
        (gaussianGraphSplit G D 1 v).symm (r, b) w = r ⟨w, hw⟩ :=
      splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 1) v (r, b) ⟨w, hw⟩
    simp only [activityOperators, activeGram, gaussianGraphRows, he]

theorem partition_positive (U : Finset V) :
    ∀ᵐ x ∂gaussianGraphLaw G D 1, 0 < partition U x := by
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) one_ne_zero ∅ (fun _ ↦ 0)]
    with x hx
  have he : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext w s
    simp [bornDefectRows]
  rw [he] at hx
  exact hx U

theorem cavityP_split (U : Finset V) (v : V) :
    let μ := gaussianGraphLaw G D 1
    Integrable (cavityP U v) μ ∧ ∀ᵐ x ∂μ, 0 ≤ cavityP U v x ∧ cavityP U v x ≤ 1 := by
  let e := gaussianGraphSplit G D 1 v
  let hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have he (z : gaussianGraphOutsideSamples G D 1 v × gaussianGraphSiteSample G D 1 v) :
      cavityP U v (e.symm z) = purity (outsideCavity U v z.1) := by
    exact congrArg purity (gaussianGraphCavityState_split_fresh U v z.1 z.2)
  have hi := (outside_purity (G := G) (NeZero.ne D) v U).1
  constructor
  · apply (hs.integrable_comp_emb e.symm.measurableEmbedding).mp
    simp only [Function.comp_def, he]
    exact hi.comp_fst (gaussianGraphSiteLaw G D 1 v)
  · filter_upwards [gaussian_cut_nonzero (G := G) (NeZero.ne D)] with x hx
    refine purity_range (gaussianGraphCavityState_posSemidef _ _ _) ?_
    rw [cavity_numbering, Matrix.trace_submatrix_equiv]
    exact FrontierFive.Cut.cutState_trace _ _ _ (hx _ _)

theorem weighted_cavity_integrable (U : Finset V) (v : V) :
    Integrable (fun x ↦ partition U x ^ 2 * cavityP U v x) (gaussianGraphLaw G D 1) := by
  obtain ⟨hi, hr⟩ := cavityP_split (G := G) (D := D) U v
  apply (partition_energy U).1.mul_bdd hi.aestronglyMeasurable (c := 1)
  filter_upwards [hr] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

theorem outside_increment (hv : v ∉ U) :
    let e := gaussianGraphSplit G D 1 v
    let ν := gaussianGraphSiteLaw G D 1 v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v,
      (∫ a, (partition (insert v U) (e.symm (r, a)) - partition U (e.symm (r, a))) ^ 2 ∂ν) =
        ∫ a, partition U (e.symm (r, a)) ^ 2 * cavityP U v (e.symm (r, a)) ∂ν := by
  intro e ν
  let hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have ha := hs.quasiMeasurePreserving.ae (partition_positive (G := G) (D := D) U)
  filter_upwards [Measure.ae_ae_of_ae_prod ha, outside_state (G := G) (NeZero.ne D) v U]
    with r hr ht
  let c := partition U (e.symm (r, 0))
  have he (a : gaussianGraphSiteSample G D 1 v) : partition U (e.symm (r, a)) = c :=
    partition_fresh hv r a
  have hp (a : gaussianGraphSiteSample G D 1 v) :
      cavityP U v (e.symm (r, a)) = purity (outsideCavity U v r) :=
    congrArg purity (gaussianGraphCavityState_split_fresh U v r a)
  have hu : ∀ᵐ a ∂ν, (partition (insert v U) (e.symm (r, a)) - c) ^ 2 =
      c ^ 2 * (gaussianProbeTrace (outsideCavity U v r) a - 1) ^ 2 := by
    filter_upwards [hr] with a hpos
    have ht' : partition (insert v U) (e.symm (r, a)) / partition U (e.symm (r, a)) =
        gaussianProbeTrace (outsideCavity U v r) a :=
      gaussianGraph_readout_split_fresh U v hv (NeZero.ne D) r a
    rw [he] at ht' hpos
    rw [(div_eq_iff hpos.ne').mp ht', ← mul_pow]
    ring
  simp_rw [he, hp]
  rw [integral_congr_ae hu, integral_const_mul, integral_const, probReal_univ, one_smul]
  exact congrArg (c ^ 2 * ·) (probe_variance (gaussianGraphCavityState_posSemidef _ _ _) ht.1).2

/-- The switched weight is the sum over supports containing v, with all
other missing vertices pinned outside the support. -/
theorem switch_energy (hv : v ∉ U) :
    (∫ x, partition U x ^ 2 * cavityP U v x ∂gaussianGraphLaw G D 1) =
      energy G D (insert v U).powerset - energy G D U.powerset := by
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have ht := Finset.subset_insert v U
  obtain ⟨hi, he⟩ := difference_energy (G := G) (D := D) ht
  have hu := weighted_cavity_integrable (G := G) (D := D) U v
  have h := Finset.sum_sdiff_eq_sub (f := fun S ↦ (D : ℝ)⁻¹ ^ supportBoundaryCount G S)
    (Finset.powerset_mono.mpr ht)
  refine Eq.trans ?_ (he.trans h)
  let f := fun x : gaussianGraphSamples G D 1 ↦ partition U x ^ 2 * cavityP U v x
  let g := fun x : gaussianGraphSamples G D 1 ↦ (partition (insert v U) x - partition U x) ^ 2
  have split (F : gaussianGraphSamples G D 1 → ℝ) (hF : Integrable F (gaussianGraphLaw G D 1)) :
      (∫ x, F x ∂gaussianGraphLaw G D 1) = ∫ r, ∫ a, F (e.symm (r, a)) ∂gaussianGraphSiteLaw G D 1 v
        ∂gaussianGraphOutsideLaw G D 1 v :=
    (hs.integral_comp' F).symm.trans
      (integral_prod (fun z ↦ F (e.symm z)) ((hs.integrable_comp_emb e.symm.measurableEmbedding).mpr hF))
  exact (split f hu).trans ((integral_congr_ae
    (outside_increment (G := G) (D := D) hv)).symm.trans (split g hi).symm)

theorem mean_cavity_le (hv : v ∉ U) :
    (∫ x, cavityP U v x ∂gaussianGraphLaw G D 1) ≤
      2 * (energy G D (insert v U).powerset - 1) := by
  let μ := gaussianGraphLaw G D 1
  obtain ⟨hi, hr⟩ := cavityP_split (G := G) (D := D) U v
  have hs := weighted_cavity_integrable (G := G) (D := D) U v
  obtain ⟨ht, he⟩ := partition_variance (G := G) (D := D) U
  calc
    _ ≤ ∫ x, 2 * (partition U x ^ 2 * cavityP U v x + (partition U x - 1) ^ 2) ∂μ := by
      refine integral_mono_ae hi ((hs.add ht).const_mul _) ?_
      filter_upwards [hr] with x hx
      change cavityP U v x ≤ 2 * (partition U x ^ 2 * cavityP U v x + (partition U x - 1) ^ 2)
      nlinarith only [mul_nonneg hx.1 (sq_nonneg (2 * partition U x - 1)),
        mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (partition U x - 1))]
    _ = _ := by
      rw [integral_const_mul, integral_add hs ht, switch_energy hv, he]
      ring

end PEPSProofs.AmplitudeFinitePowers
