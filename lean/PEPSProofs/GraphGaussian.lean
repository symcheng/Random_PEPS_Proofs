import PEPSProofs.FreshSiteIntegral
import PEPSProofs.GaussianLogProbe
import PEPSProofs.GraphPartial

/-! Independent Gaussian site samples for the finite graph in `def:cavity`.
Every partial contraction is positive almost surely, so the actual cavity ratios
have nonzero denominators on a common event. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix ComplexOrder

namespace PEPSProofs

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

abbrev gaussianGraphSiteSample (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) (v : V) :=
  Sample (Fin p × Fin (Fintype.card (SiteIndex G D v)))

/-- The underlying independent Gaussian arrays, one per vertex. -/
abbrev gaussianGraphSamples (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) :=
  (v : V) → gaussianGraphSiteSample G D p v

abbrev gaussianGraphOutsideSamples (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) (v : V) :=
  (w : {u : V // u ≠ v}) → gaussianGraphSiteSample G D p w.1

/-- Split one Gaussian site from its independent outside samples. -/
abbrev gaussianGraphSplit (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) (v : V) :=
  splitFreshVertex (A := gaussianGraphSiteSample G D p) v

noncomputable def gaussianGraphSiteLaw (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) (v : V) :
    Measure (gaussianGraphSiteSample G D p v) :=
  law _

/-- The original law of independent standard circular complex coordinates at all vertices. -/
noncomputable def gaussianGraphLaw (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) :
    Measure (gaussianGraphSamples G D p) :=
  Measure.pi (gaussianGraphSiteLaw G D p)

noncomputable def gaussianGraphOutsideLaw (G : SimpleGraph V) [DecidableRel G.Adj] (D p : ℕ) (v : V) :
    Measure (gaussianGraphOutsideSamples G D p v) :=
  Measure.pi fun w : {u : V // u ≠ v} => gaussianGraphSiteLaw G D p w.1

instance (v : V) : IsProbabilityMeasure (gaussianGraphSiteLaw G D p v) :=
  inferInstanceAs (IsProbabilityMeasure (law (Fin p × Fin (Fintype.card (SiteIndex G D v)))))

instance : IsProbabilityMeasure (gaussianGraphLaw G D p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (gaussianGraphSiteLaw G D p)))

instance (v : V) : IsProbabilityMeasure (gaussianGraphOutsideLaw G D p v) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun w : {u : V // u ≠ v} => gaussianGraphSiteLaw G D p w.1))

theorem gaussianGraphSplit_measurePreserving (v : V) :
    MeasurePreserving (gaussianGraphSplit G D p v) (gaussianGraphLaw G D p)
      ((gaussianGraphOutsideLaw G D p v).prod (gaussianGraphSiteLaw G D p v)) :=
  splitFreshVertex_measurePreserving (gaussianGraphSiteLaw G D p) v

/-- Translate the finite Gaussian array indices to the native incident-edge indices. -/
noncomputable def gaussianGraphRows (x : gaussianGraphSamples G D p) : SiteRows G D p :=
  fun v s i => coordinate (s, Fintype.equivFin _ i) (x v)

@[fun_prop] theorem measurable_gaussianGraphRows :
    Measurable (gaussianGraphRows : gaussianGraphSamples G D p → SiteRows G D p) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro s
  apply Measurable.of_eval
  intro i
  simp only [gaussianGraphRows, coordinate_apply]
  fun_prop

private theorem measurable_activeGram_entry (v : V) (i j : SiteIndex G D v) :
    Measurable (fun x : gaussianGraphSamples G D p => activeGram (gaussianGraphRows x) v i j) := by
  simp only [activeGram, Matrix.of_apply]
  fun_prop

private theorem measurable_gaussianGraph_activityOperators_entry (U : Finset V)
    (v : V) (i j : SiteIndex G D v) : Measurable
      (fun x : gaussianGraphSamples G D p => activityOperators (gaussianGraphRows x) U v i j) := by
  by_cases hv : v ∈ U
  · simpa only [activityOperators, hv, ite_true] using measurable_activeGram_entry (p := p) v i j
  · simp only [activityOperators, hv, ite_false]
    exact measurable_const

/-- The normalized partial contraction is measurable in all its Gaussian input arrays. -/
@[fun_prop] theorem measurable_gaussianGraph_partialContraction (U : Finset V) :
    Measurable (fun x : gaussianGraphSamples G D p => partialContraction (gaussianGraphRows x) U) := by
  simp only [partialContraction, doubleContraction, Complex.re_sum]
  exact (Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_prod _ fun v _ =>
      measurable_gaussianGraph_activityOperators_entry U v (atSite v a) (atSite v b))).div_const _

/-- A cavity matrix reindexed by the finite standard basis of the Gaussian probe. -/
noncomputable def gaussianGraphCavityState (A : SiteRows G D p) (U : Finset V) (v : V) :
    Matrix (Fin (Fintype.card (SiteIndex G D v))) (Fin (Fintype.card (SiteIndex G D v))) ℂ :=
  let e := (Fintype.equivFin (SiteIndex G D v)).symm
  (cavityState (activityOperators A U) v).submatrix e e

private theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

theorem gaussianGraphCavityState_posSemidef [NeZero p] (A : SiteRows G D p) (U : Finset V)
    (v : V) : (gaussianGraphCavityState A U v).PosSemidef :=
  (Matrix.posSemidef_submatrix_equiv _).mpr (activity_cavityState_posSemidef A U v)

theorem gaussianGraphCavityState_trace_one (A : SiteRows G D p) (U : Finset V) (v : V)
    (hv : v ∉ U) (hF : partialContraction A U ≠ 0) : (gaussianGraphCavityState A U v).trace = 1 := by
  unfold gaussianGraphCavityState
  rw [trace_submatrix_equiv, activity_cavityState_trace_one A U v hv hF]

@[fun_prop] theorem measurable_gaussianGraphCavityState (U : Finset V) (v : V) :
    Measurable (fun x : gaussianGraphSamples G D p => gaussianGraphCavityState (gaussianGraphRows x) U v) := by
  classical
  have h_kernel (i j : SiteIndex G D v) : Measurable (fun x : gaussianGraphSamples G D p =>
      cavityKernel (activityOperators (gaussianGraphRows x) U) v i j) := by
    simp only [cavityKernel]
    apply Finset.measurable_fun_sum
    intro ket _
    apply Finset.measurable_fun_sum
    intro bra _
    by_cases h : atSite v bra = i ∧ atSite v ket = j
    · simp only [h]
      exact Finset.measurable_fun_prod _ fun w _ =>
        measurable_gaussianGraph_activityOperators_entry U w (atSite w ket) (atSite w bra)
    · simp only [h, ite_false]
      exact measurable_const
  have h_trace : Measurable (fun x : gaussianGraphSamples G D p =>
      (cavityKernel (activityOperators (gaussianGraphRows x) U) v).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_fun_sum _ fun j _ => h_kernel j j
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact h_trace.inv.mul (h_kernel _ _)

private theorem gaussianGraphRows_gram_reindex (x : gaussianGraphSamples G D p) (v : V) :
    let e := (Fintype.equivFin (SiteIndex G D v)).symm
    (activeGram (gaussianGraphRows x) v).submatrix e e = gaussianProbeMatrix (x v) := by
  intro e
  ext i j
  rw [gaussianProbeMatrix_apply]
  simp [Matrix.submatrix_apply, activeGram, gaussianGraphRows, gaussianSiteEntry, e]

/-- The actual normalized graph insertion ratio as a Gaussian readout. -/
theorem gaussianGraph_readout_eq_cavityTrace [NeZero p] (x : gaussianGraphSamples G D p)
    (U : Finset V) (v : V) (hv : v ∉ U) (hD : D ≠ 0) :
    partialContraction (gaussianGraphRows x) (insert v U) / partialContraction (gaussianGraphRows x) U =
      gaussianProbeTrace (gaussianGraphCavityState (gaussianGraphRows x) U v) (x v) := by
  rw [activity_readout_eq_cavityTrace _ _ v hv hD, gaussianProbeTrace, gaussianGraphCavityState,
    ← gaussianGraphRows_gram_reindex x v]
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]

private theorem gaussianGraph_activityOperators_fresh_off {U : Finset V} {v : V}
    (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v)
    (w : V) (hw : w ≠ v) :
    activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U w =
      activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, b))) U w := by
  have h_eq : (gaussianGraphSplit G D p v).symm (r, a) w =
      (gaussianGraphSplit G D p v).symm (r, b) w :=
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, a) ⟨w, hw⟩).trans
      (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, b) ⟨w, hw⟩).symm
  simp only [activityOperators, activeGram, gaussianGraphRows, h_eq]

private theorem gaussianGraph_activityOperators_fresh {U : Finset V} {v : V} (hv : v ∉ U)
    (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v) :
    activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U =
      activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, b))) U := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [activityOperators, hv, ite_false]
  · exact gaussianGraph_activityOperators_fresh_off r a b w hw

/-- Replacing the sample at a site leaves its cavity matrix unchanged. -/
theorem gaussianGraphCavityState_split_fresh (U : Finset V) (v : V)
    (r : gaussianGraphOutsideSamples G D p v) (a : gaussianGraphSiteSample G D p v) :
    gaussianGraphCavityState (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U v =
      gaussianGraphCavityState (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) U v := by
  have h := cavityKernel_congr_off_root v (gaussianGraph_activityOperators_fresh_off (U := U) r a 0)
  simp only [gaussianGraphCavityState, cavityState, h]

/-- The cavity for an inactive vertex depends on the other site samples only. -/
theorem gaussianGraph_readout_split_fresh [NeZero p] (U : Finset V) (v : V) (hv : v ∉ U)
    (hD : D ≠ 0) (r : gaussianGraphOutsideSamples G D p v) (a : gaussianGraphSiteSample G D p v) :
    let x := (gaussianGraphSplit G D p v).symm (r, a)
    let x_rest := (gaussianGraphSplit G D p v).symm (r, 0)
    partialContraction (gaussianGraphRows x) (insert v U) / partialContraction (gaussianGraphRows x) U =
      gaussianProbeTrace (gaussianGraphCavityState (gaussianGraphRows x_rest) U v) a := by
  intro x x_rest
  have hA : gaussianGraphCavityState (gaussianGraphRows x) U v =
      gaussianGraphCavityState (gaussianGraphRows x_rest) U v := gaussianGraphCavityState_split_fresh U v r a
  rw [gaussianGraph_readout_eq_cavityTrace x U v hv hD, hA,
    show x v = a from splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) v (r, a)]

private theorem gaussianGraph_partialContraction_outside_of_ae_pos (U : Finset V) (v : V)
    (hv : v ∉ U) (h_pos : ∀ᵐ x ∂gaussianGraphLaw G D p, 0 < partialContraction (gaussianGraphRows x) U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      0 < partialContraction (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) U := by
  let e := gaussianGraphSplit G D p v
  let ν := gaussianGraphSiteLaw G D p v
  let μ_rest := gaussianGraphOutsideLaw G D p v
  let F (x : gaussianGraphSamples G D p) := partialContraction (gaussianGraphRows x) U
  have h_mp := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v
  have h_prod : ∀ᵐ z ∂μ_rest.prod ν, 0 < F (e.symm z) :=
    (h_mp.symm e).quasiMeasurePreserving.ae (p := fun x => 0 < F x) h_pos
  filter_upwards [Measure.ae_ae_of_ae_prod h_prod] with r hr
  have h_const : ∀ᵐ a ∂ν, 0 < F (e.symm (r, 0)) := by
    filter_upwards [hr] with a ha
    simpa only [F, e, partialContraction, gaussianGraph_activityOperators_fresh hv r a 0] using ha
  exact h_const.exists.elim fun _ h => h

/-- All partial contractions of the independent Gaussian input are positive almost surely.
At each insertion the fresh tensor has the original Gaussian law, while the preceding
contraction and cavity matrix depend on the other tensors. -/
theorem gaussianGraph_partialContraction_ae_pos (hD : D ≠ 0) (hp : 1 < p) :
    ∀ᵐ x ∂gaussianGraphLaw G D p, ∀ U : Finset V, 0 < partialContraction (gaussianGraphRows x) U := by
  classical
  have : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  apply ae_all_iff.2
  intro U
  induction U using Finset.induction_on with
  | empty => exact ae_of_all _ fun x => by rw [partialContraction_empty _ hD]; norm_num
  | insert v U hv ih =>
    let ν := gaussianGraphSiteLaw G D p v
    let μ_rest := gaussianGraphOutsideLaw G D p v
    let e := gaussianGraphSplit G D p v
    let F (U : Finset V) (x : gaussianGraphSamples G D p) := partialContraction (gaussianGraphRows x) U
    have h_mp := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v
    have h_old_rest : ∀ᵐ r ∂μ_rest, 0 < F U (e.symm (r, 0)) := by
      exact gaussianGraph_partialContraction_outside_of_ae_pos U v hv ih
    have h_new_meas : MeasurableSet {z | 0 < F (insert v U) (e.symm z)} :=
      measurableSet_lt measurable_const ((measurable_gaussianGraph_partialContraction _).comp e.symm.measurable)
    have h_new_prod : ∀ᵐ z ∂μ_rest.prod ν, 0 < F (insert v U) (e.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae h_new_meas).2
      filter_upwards [h_old_rest] with r hr
      let A := gaussianGraphRows (e.symm (r, 0))
      let τ := gaussianGraphCavityState A U v
      have hτ : τ.PosSemidef := gaussianGraphCavityState_posSemidef A U v
      have h_trace : τ.trace = 1 := gaussianGraphCavityState_trace_one A U v hv hr.ne'
      have h_probe : ∀ᵐ a ∂ν, 0 < gaussianProbeTrace τ a := gaussianProbeTrace_ae_pos hp τ hτ h_trace
      filter_upwards [h_probe] with a ha
      have h_ops := gaussianGraph_activityOperators_fresh hv r a 0
      have h_pos : 0 < F U (e.symm (r, a)) := by
        simpa only [F, e, partialContraction, h_ops] using hr
      have h_ratio : 0 < F (insert v U) (e.symm (r, a)) / F U (e.symm (r, a)) := by
        rw [show F (insert v U) (e.symm (r, a)) / F U (e.symm (r, a)) = gaussianProbeTrace τ a from
          gaussianGraph_readout_split_fresh U v hv hD r a]
        exact ha
      simpa only [zero_mul] using (lt_div_iff₀ h_pos).mp h_ratio
    have h : ∀ᵐ x ∂gaussianGraphLaw G D p, 0 < F (insert v U) (e.symm (e x)) :=
      h_mp.quasiMeasurePreserving.ae (p := fun z => 0 < F (insert v U) (e.symm z)) h_new_prod
    filter_upwards [h] with x hx
    change 0 < F (insert v U) x
    rwa [e.symm_apply_apply] at hx

/-- Removing the fresh site from the sample space preserves almost-sure positivity of a previously
retained set. The inserted zero array merely fills the unused vertex. -/
theorem gaussianGraph_partialContractionOutside_ae_pos (hD : D ≠ 0) (hp : 1 < p)
    (U : Finset V) (v : V) (hv : v ∉ U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      0 < partialContraction (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, 0))) U :=
  gaussianGraph_partialContraction_outside_of_ae_pos U v hv
    ((gaussianGraph_partialContraction_ae_pos hD hp).mono fun _ h => h U)

end PEPSProofs
