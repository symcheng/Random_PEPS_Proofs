import PEPSProofs.CheckerboardScaledMatrix

/-! The trace difference of the two insertions in fd:eq:checker6AB.
Keep the external history weight inside both Gaussian integrals.
The projected positive output is averaged separately by Haar invariance. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

open FrontierFive (Cut)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

def traceScore (h : H → Fin p) (z : gaussianGraphSamples G D p) : ℝ :=
  let A := gaussianGraphRows z
  let Z := checkerboardInserted c x hx (bornDefectRows A H h)
  (checkerboardLocalSquares c x hx A H U B h).w * ((Z U).trace.re - (Z B).trace.re) ^ 2

def traceInput (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  (partialTraceRight (childDifference c x hx H U B h z))ᵀ

section

local instance (d : Cut G) (v : V) : DecidableEq (d.FreshEdge v) := Classical.decEq _

private abbrev inputEnumeration (D : ℕ) : Fintype (InputsAt c x D) := inferInstance

theorem trace_input_score [NeZero D] [NeZero p]
    [ι : Fintype (InputsAt c x D)] (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    checkerboardInputScore c x hx H U B false h z =
      bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
        ‖traceInput c x hx H U B h z‖ ^ 2 := by
  have hi : ι = inputEnumeration c x D := Subsingleton.elim _ _
  subst ι
  simp only [checkerboardInputScore, checkerboardInputEnergy, Bool.false_eq_true, ↓reduceIte,
    Cut.contactScalarMass, traceInput, Matrix.frobenius_norm_transpose, childDifference,
    checkerboardChildMarginal_sub, checkerboardChildMarginal_cutState]

end

theorem trace_input_sub (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    let A := bornDefectRows (gaussianGraphRows z) H h
    traceInput c x hx H U B h z = rootDensity c x hx A U - rootDensity c x hx A B := by
  intro A
  have sub {I J : Type} [Fintype J] (T S : Matrix (I × J) (I × J) ℂ) :
      partialTraceRight (T - S) = partialTraceRight T - partialTraceRight S :=
    (Matrix.partialTraceRightLM (α := I) (β := J)).map_sub T S
  rw [traceInput, childDifference, checkerboardChildMarginal_sub, sub, Matrix.transpose_sub]
  rfl

theorem trace_input_zero (h : H → Fin p) (z : gaussianGraphSamples G D p)
    (hu : (rootDensity c x hx (bornDefectRows (gaussianGraphRows z) H h) U).trace = 1)
    (hb : (rootDensity c x hx (bornDefectRows (gaussianGraphRows z) H h) B).trace = 1) :
    (traceInput c x hx H U B h z).trace = 0 := by
  rw [trace_input_sub, Matrix.trace_sub, hu, hb, sub_self]

variable {a : ℕ} {g : gaussianGraphSiteSample G D p x → RowSample c x D a}

theorem trace_at_root [NeZero D] [NeZero p] (hu : x ∈ U) (h : H → Fin p)
    (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p) :
    let A := gaussianGraphRows z
    let R := bornDefectRows A H h
    let r := gaussianProbeTrace (rootDensity c x hx R U) (g (z x))
    let s := gaussianProbeTrace (rootDensity c x hx A U) (checkerboardFullSample c x hx (z x))
    traceScore c x hx H U B h z =
      bornTiltWeight A H (U \ (c.fullDeletion x).removed) h *
        (gaussianProbeTrace (traceInput c x hx H U B h z) (g (z x)) ^ 2 / |r * s|) := by
  intro A R r s
  let d := c.fullDeletion x
  let Z (L : SiteRows G D p) := (checkerboardInsertion c x hx (activeGram L x)
    (d.cutState L U)).trace.re
  have hz (L : SiteRows G D p) : 0 ≤ Z L :=
    (Complex.nonneg_iff.mp (checkerboard_active_insertion_psd c x hx L U hu).trace_nonneg).1
  have hr : Z R = (RowsAt c x D : ℝ) * r := (hv z (d.cutState R U)).2
  have hs : Z A = (RowsAt c x D : ℝ) * s :=
    checkerboardInsertion_trace_fullSample c x hx U hu z (d.cutState A U)
  have hd : (RowsAt c x D : ℝ) ≠ 0 := by
    have hD := NeZero.pos D
    unfold RowsAt
    positivity
  let X := checkerboardInsertion c x hx (activeGram R x)
  have he := (hv z (d.cutState R U - d.cutState R B)).2
  change (X (_ - _)).trace.re = (RowsAt c x D : ℝ) *
    gaussianProbeTrace (traceInput c x hx H U B h z) (g (z x)) at he
  rw [map_sub, Matrix.trace_sub, Complex.sub_re] at he
  change bornTiltWeight A H (U \ d.removed) h / (Z R * Z A) *
    ((X (d.cutState R U)).trace.re - (X (d.cutState R B)).trace.re) ^ 2 = _
  rw [he, hr, hs, mul_pow]
  exact cancel_rows _ _ hd (hr ▸ hz R) (hs ▸ hz A)

theorem trace_fixed [NeZero D] [NeZero p] (hu : x ∈ U) (h : H → Fin p)
    (hv : RootView c x hx H h g) (z : gaussianGraphSamples G D p)
    (y : gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p)
    (hy : ∀ u, y u x = u) (ho : ∀ u v, v ≠ x → y u v = z v) :
    let A := gaussianGraphRows z
    let T := rootDensity c x hx (bornDefectRows A H h) U
    let F := rootDensity c x hx A U
    ∀ u, traceScore c x hx H U B h (y u) =
      bornTiltWeight A H (U \ (c.fullDeletion x).removed) h *
        (gaussianProbeTrace (traceInput c x hx H U B h z) (g u) ^ 2 /
          |gaussianProbeTrace T (g u) * gaussianProbeTrace F (checkerboardFullSample c x hx u)|) := by
  intro A T F u
  obtain ⟨hw, hf, ht, he⟩ := exterior_fixed c x hx H U B h (y u) z (ho u)
  have hm : traceInput c x hx H U B h (y u) = traceInput c x hx H U B h z := by
    unfold traceInput
    rw [he]
  rw [trace_at_root c x hx H U B hu h hv (y u), hw, hf, ht, hm, hy]

theorem trace_site [NeZero D] [NeZero p] (hD : 7 ≤ D) (hs : x ∈ c.selectedEndpoints)
    (hu : x ∈ U) (h : H → Fin p) (z : gaussianGraphSamples G D p)
    (he : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) U).trace ≠ 0)
    (heB : ((c.fullDeletion x).cutGram (bornDefectRows (gaussianGraphRows z) H h) B).trace ≠ 0)
    (hf : ((c.fullDeletion x).cutGram (gaussianGraphRows z) U).trace ≠ 0)
    (y : gaussianGraphSiteSample G D p x → gaussianGraphSamples G D p)
    (hy : ∀ u, y u x = u) (ho : ∀ u v, v ≠ x → y u v = z v) :
    let k := (if x ∈ H then 1 else p) * RowsAt c x D
    (rowFactor D (c.profile x).1 k : ℝ) *
      (∫ u, traceScore c x hx H U B h (y u) ∂gaussianGraphSiteLaw G D p x) ≤
      bornScalar D (c.profile x).1 k (p * RowsAt c x D) * checkerboardInputScore c x hx H U B false h z := by
  dsimp only
  rw [trace_input_score]
  obtain ⟨a, g, -, hk, hv, hb⟩ := root_view c x hx H U hD hs hu h z he hf
  have ht := trace_input_zero c x hx H U B h z
    (checkerboardRootInputCoefficient_trace c x hx _ U he)
    (checkerboardRootInputCoefficient_trace c x hx _ B heB)
  have hm := (hb.scalar _ ht).2
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  simp_rw [trace_fixed c x hx H U B hu h hv z y hy ho]
  rw [integral_const_mul, mul_left_comm, ← hk]
  refine (mul_le_mul_of_nonneg_left hm hw).trans_eq ?_
  rw [mul_left_comm]

theorem trace_measurable (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Measurable (traceScore (D := D) c x hx H U B h) ∧
    ∀ z : gaussianGraphSamples G D p, 0 ≤ traceScore c x hx H U B h z := by
  have ht (S) (hs : x ∈ S) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := D) c x hx H S h hs))
  exact ⟨(measurable_cbWeight c x hx H U B h hu).mul (((ht U hu).sub (ht B hb)).pow_const 2),
    fun z ↦ mul_nonneg (checkerboard_squares_weight c x hx _ H U B h hu) (sq_nonneg _)⟩

theorem trace_integrable [NeZero D] [NeZero p] (hD : 7 ≤ D) (hp : 1 < p)
    (hs : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) :
    Integrable (traceScore c x hx H U B h) (gaussianGraphLaw G D p) := by
  obtain ⟨hm, hn⟩ := trace_measurable (D := D) c x hx H U B h hu hb
  have hi := checkerboard_trace_integrable (by omega : 4 ≤ D) c x hx hs H U B h hu hb
  refine (hi.const_mul ((p : ℝ) ^ H.card)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz hr
  rw [Real.norm_of_nonneg (hn z), traceScore,
    checkerboard_scalar_cancel (NeZero.ne D) c x hx H U B h hu z (hz U) (hr U)]
  exact mul_le_mul_of_nonneg_right (bornTiltWeight_le_history_count _ H _ h (hz _)) (sq_nonneg _)

theorem trace_history [NeZero D] [NeZero p] (hD : 7 ≤ D) (hp : 1 < p)
    (hs : x ∈ c.selectedEndpoints) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p) :
    let k := (if x ∈ H then 1 else p) * RowsAt c x D
    let μ := gaussianGraphLaw G D p
    (rowFactor D (c.profile x).1 k : ℝ) * (∫ z, traceScore c x hx H U B h z ∂μ) ≤
      bornScalar D (c.profile x).1 k (p * RowsAt c x D) *
        ∫ z, checkerboardInputScore c x hx H U B false h z ∂μ := by
  intro k μ
  rw [← integral_const_mul, ← integral_const_mul]
  refine integrate_at x ((trace_integrable c x hx H U B hD hp hs hu hb h).const_mul _)
    ((checkerboard_input_weighted (D := D) hp c x hx H U B false h).1.const_mul _) ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz hr
  intro y hy ho
  rw [integral_const_mul]
  exact trace_site c x hx H U B hD hs hu h z
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ U (hr U) (c.fullDeletion x))
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ B (hr B) (c.fullDeletion x))
    (Cut.cutGram_trace_ne_zero_of_partialContraction_pos _ U (hz U) (c.fullDeletion x)) y hy ho

end PEPSProofs.ReadoutBorn.CheckerboardScale
