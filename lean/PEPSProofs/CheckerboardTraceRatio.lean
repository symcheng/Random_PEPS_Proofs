import PEPSProofs.CheckerboardRootHaarSpectatorIntegrability

/-! The trace difference divided by the full-region trace has a finite
second moment. The local row sample is taken from the graph itself. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

def checkerboardInserted (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) :=
  checkerboardInsertion c x hx (activeGram A x) ((c.fullDeletion x).cutState A U)

private theorem cbMeasurable_reindex {Ω I J : Type*} [MeasurableSpace Ω]
    (e : I ≃ J) (M : Ω → Matrix I I ℂ) (N : Ω → Matrix J J ℂ)
    (he : ∀ z, (M z).submatrix e.symm e.symm = N z) (hn : Measurable N) : Measurable M := by
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h (z) : N z (e i) (e j) = M z i j := by
    rw [← he z, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hm : Measurable (fun z ↦ N z (e i) (e j)) :=
    (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp hn)
  simpa only [h] using hm

set_option maxHeartbeats 1400000 in
theorem measurable_checkerboardInserted (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U : Finset V) (hu : x ∈ U) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      checkerboardInserted c x hx (gaussianGraphRows z) U) := by
  let e := c.splitSelectedFrontier (D := D) x
  have he (A : SiteRows G D p) :
      (checkerboardInserted c x hx A U).submatrix e.symm e.symm = c.contactLocalOutput x hx A U := by
    rw [checkerboardInserted, checkerboardInsertion_eq_rectangular c x hx A U hu,
      checkerboardChildMarginal_cutState]
    rfl
  exact cbMeasurable_reindex e _ (fun z ↦ c.contactLocalOutput x hx (gaussianGraphRows z) U)
    (fun z ↦ he (gaussianGraphRows z)) (c.measurable_contactLocalOutput x hx U)

theorem measurable_cbTrace {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {Z : Ω → Matrix I I ℂ} (h : Measurable Z) : Measurable (fun z ↦ (Z z).trace) := by
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp h)

theorem measurable_cbDefect (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U : Finset V) (h : H → Fin p) (hu : x ∈ U) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      checkerboardInserted c x hx (bornDefectRows (gaussianGraphRows z) H h) U) := by
  exact measurable_bornDefect_of_rows (fun A ↦ checkerboardInserted c x hx A U)
    H h (measurable_checkerboardInserted c x hx U hu)

def checkerboardTraceCharge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) : ℝ :=
  let R := bornDefectRows (gaussianGraphRows z) H h
  let Z := checkerboardInserted c x hx R U
  let Z' := checkerboardInserted c x hx R B
  ((Z.trace.re - Z'.trace.re) / Z.trace.re) ^ 2

theorem measurable_checkerboardTraceCharge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Measurable (checkerboardTraceCharge (D := D) c x hx H U B h) := by
  have hm (W : Finset V) (hw : x ∈ W) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := D) c x hx H W h hw))
  exact (((hm U hu).sub (hm B hb)).div (hm U hu)).pow_const 2

private theorem cbTrace_div_bound (w : ℂ) (b a : ℝ) (ha : a ≠ 0) :
    ((a * w.re) / (a * b)) ^ 2 ≤ Complex.normSq (w / (b : ℂ)) := by
  rw [mul_div_mul_left _ _ ha]
  simpa only [Complex.div_ofReal_re, pow_two] using Complex.re_sq_le_normSq (w / (b : ℂ))

variable [NeZero D] [NeZero p]

set_option maxHeartbeats 1300000 in
theorem checkerboard_trace_integrable_of_sample (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B)
    {k : ℕ} (hk : 2 < k)
    {sample : gaussianGraphSiteSample G D p x → Sample (Fin k × (c.FreshEdge x → Fin D))}
    (hMap : MeasurePreserving sample (gaussianGraphSiteLaw G D p x)
      (law (Fin k × (c.FreshEdge x → Fin D))))
    (hr : ∀ (z : gaussianGraphSamples G D p) K,
      (checkerboardInsertion c x hx (activeGram (bornDefectRows (gaussianGraphRows z) H h) x) K).trace.re =
      ((D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) : ℝ) *
        gaussianProbeTrace (checkerboardRootInputCoefficient c x hx K) (sample (z x))) :
    Integrable (checkerboardTraceCharge c x hx H U B h) (gaussianGraphLaw G D p) := by
  refine (checkerboard_sample_scalar_integrable c x hx H U B h hk hMap).mono'
    (measurable_checkerboardTraceCharge c x hx H U B h hu hb).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  let A := bornDefectRows (gaussianGraphRows z) H h
  let a : ℝ := ((D ^ (c.profile x).2 * D ^ (c.profile x).1 : ℕ) : ℝ)
  have ha : a ≠ 0 := by have hD := NeZero.pos D; unfold a; positivity
  have he (K) : (checkerboardInsertion c x hx (activeGram A x) K).trace.re =
      a * (deletionJointOutput (checkerboardChildMarginal c x hx K) (sample (z x))).trace.re := by
    rw [deletionJointOutput_trace]
    exact hr z K
  dsimp only [checkerboardTraceCharge, checkerboardInserted]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_re, ← Matrix.trace_sub,
    ← map_sub, he, he, checkerboardChildMarginal_sub]
  exact cbTrace_div_bound _ _ a ha

/-- A selected endpoint has enough Gaussian rows even when measured.
Both choices use the same physical sample as the child inputs. -/
theorem checkerboard_trace_integrable (hD : 4 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V) (h : H → Fin p)
    (hu : x ∈ U) (hb : x ∈ B) :
    Integrable (checkerboardTraceCharge c x hx H U B h) (gaussianGraphLaw G D p) := by
  have hk (n : ℕ) (hn : 0 < n) : 2 < n * D ^ (c.profile x).2 * D ^ (c.profile x).1 :=
    lt_of_lt_of_le (by decide : 2 < 4)
      (checkerboard_four_le_retained_rows hD (c.selectedEndpoints_profile_pos x hsel) hn)
  by_cases hm : x ∈ H
  · have hs := hk 1 (by decide)
    rw [one_mul] at hs
    refine checkerboard_trace_integrable_of_sample c x hx H U B h hu hb hs
      (checkerboardSliceSample_measurePreserving c x hx (h ⟨x, hm⟩)) ?_
    exact fun z K ↦ checkerboardInsertion_trace_sliceSample c x hx H U h hm hu z K
  · refine checkerboard_trace_integrable_of_sample c x hx H U B h hu hb (hk p (NeZero.pos p))
      (checkerboardFullSample_measurePreserving c x hx) ?_
    intro z K
    rw [checkerboard_unmeasuredRoot_gram _ _ _ _ hm]
    exact checkerboardInsertion_trace_fullSample c x hx U hu z K

end PEPSProofs.ReadoutBorn
