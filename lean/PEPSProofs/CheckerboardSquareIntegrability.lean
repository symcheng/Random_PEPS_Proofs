import PEPSProofs.CheckerboardTraceRatio
import PEPSProofs.CheckerboardSquareMean

/-! Integrability of both local squares before averaging over histories. -/

open Matrix MeasureTheory
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open FrontierTracelessBasis (Direction)

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

private theorem cbMeasurePair {Z : Ω → Matrix I I ℂ} (h : Measurable Z)
    (M : Matrix I I ℂ) : Measurable (fun z ↦ (Z z * M).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)).mul_const _

private theorem cbTraceNorm {Z : Matrix I I ℂ} (h : Z.PosSemidef) :
    (Z.trace.re : ℂ) = Z.trace :=
  Complex.ext rfl (Complex.ofReal_im _ |>.trans (Complex.nonneg_iff.mp h.trace_nonneg).2)

private theorem cbDensityBound [DecidableEq I] {Z : Matrix I I ℂ} (h : Z.PosSemidef) (M : Matrix I I ℂ) :
    Complex.normSq (((Z.trace⁻¹ • Z) * M).trace) ≤ ‖M‖ ^ 2 := by
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.normSq_eq_norm_sq, norm_smul,
    norm_inv, show ‖Z.trace‖ = Z.trace.re by
      calc ‖Z.trace‖ = ‖(Z.trace.re : ℂ)‖ := congrArg _ (cbTraceNorm h).symm
           _ = Z.trace.re := by rw [Complex.norm_real, Real.norm_of_nonneg
             (Complex.nonneg_iff.mp h.trace_nonneg).1]]
  apply pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1)
    (norm_nonneg _))
  by_cases he : Z.trace.re = 0
  · simp [he]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (Complex.nonneg_iff.mp h.trace_nonneg).1
    (Ne.symm he))).mpr (h.norm_trace_mul_le _)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D p : ℕ}

theorem measurable_cbWeight (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      (checkerboardLocalSquares c x hx (gaussianGraphRows z) H U B h).w) := by
  have hm := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_cbDefect (D := D) c x hx H U h hu))
  have hn := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_checkerboardInserted (D := D) (p := p) c x hx U hu))
  exact (measurable_gaussianGraph_bornTiltWeight H (U \ (c.fullDeletion x).removed) h).div (hm.mul hn)

theorem measurable_cbMatrix (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Measurable (checkerboardLocalScore D c x hx H U B p cbMatrix h) := by
  have hm := measurable_cbDefect (D := D) c x hx H U h hu
  have hn := measurable_cbDefect (D := D) c x hx H B h hb
  unfold checkerboardLocalScore cbMatrix
  refine (measurable_cbWeight c x hx H U B h hu).mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  simp only [checkerboardLocalSquares, map_sub]
  exact Complex.continuous_normSq.measurable.comp
    ((cbMeasurePair hm (c.selectedProduct j)).sub (cbMeasurePair hn (c.selectedProduct j)))

theorem measurable_cbScalar (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Measurable (checkerboardLocalScore D c x hx H U B p cbScalar h) := by
  have hu' := measurable_cbTrace (measurable_cbDefect (D := D) c x hx H U h hu)
  have hn := measurable_cbDefect (D := D) c x hx H B h hb
  have hb' := measurable_cbTrace hn
  unfold checkerboardLocalScore cbScalar
  refine (measurable_cbWeight c x hx H U B h hu).mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  simp only [checkerboardLocalSquares, map_sub, Matrix.trace_sub, map_smul, smul_eq_mul]
  exact Complex.continuous_normSq.measurable.comp
    ((hu'.sub hb').mul (hb'.inv.mul (cbMeasurePair hn (c.selectedProduct j))))

private theorem cbCharge_cancel {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    c / d / (a / c * (b / d)) * (a / c - t) ^ 2 =
      a / b * ((a / c - t) / (a / c)) ^ 2 := by
  field_simp

theorem checkerboard_scalar_cancel (hD : D ≠ 0) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (z : gaussianGraphSamples G D p)
    (ho : 0 < partialContraction (gaussianGraphRows z) U)
    (hr : 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H h) U) :
    let A := gaussianGraphRows z
    let R := bornDefectRows A H h
    let Z := checkerboardInserted c x hx R
    (checkerboardLocalSquares c x hx A H U B h).w * ((Z U).trace.re - (Z B).trace.re) ^ 2 =
      bornTiltWeight A H (U \ c.removed) h * checkerboardTraceCharge c x hx H U B h z := by
  intro A R Z
  dsimp only [checkerboardLocalSquares, checkerboardTraceCharge, Z, checkerboardInserted]
  rw [bornTiltWeight, bornTiltWeight, partialContraction_ratio_eq_cutGram_trace_ratio hD,
    partialContraction_ratio_eq_cutGram_trace_ratio hD, activeInsertion_trace_real_ratio c x hx R U hu,
    activeInsertion_trace_real_ratio c x hx A U hu]
  exact cbCharge_cancel (positive_cutTrace_of_contraction c R U hr)
    (positive_cutTrace_of_contraction c A U ho)
    (positive_cutTrace_of_contraction (c.fullDeletion x) R U hr)
    (positive_cutTrace_of_contraction (c.fullDeletion x) A U ho) _

theorem checkerboard_scalar_factor (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (H U B : Finset V) (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    let Z := checkerboardInserted c x hx (bornDefectRows A H h)
    let s := checkerboardLocalSquares c x hx A H U B h
    cbScalar s = s.w * ((Z U).trace.re - (Z B).trace.re) ^ 2 *
      ∑ j, Complex.normSq (checkerboardCoordinate c j ((Z B).trace⁻¹ • Z B)) := by
  intro Z s
  have he : (Z U).trace - (Z B).trace =
      (((Z U).trace.re - (Z B).trace.re : ℝ) : ℂ) := by
    have ht (W : Finset V) (hw : x ∈ W) : ((Z W).trace.re : ℂ) = (Z W).trace :=
      cbTraceNorm (checkerboard_active_insertion_psd c x hx (bornDefectRows A H h) W hw)
    rw [Complex.ofReal_sub, ht U hu, ht B hb]
  rw [cbScalar, mul_assoc]
  apply congrArg (s.w * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [s, checkerboardLocalSquares]
  rw [map_sub, Matrix.trace_sub]
  change Complex.normSq (((Z U).trace - (Z B).trace) * _) = _
  rw [he, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  rfl

variable [NeZero D] [NeZero p]

/-- The child weight and both denominators cancel against the square
of the trace, leaving the parent weight times the scalar charge. -/
theorem checkerboard_scalar_integrable (hD : 4 ≤ D) (hp : 1 < p) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V)
    (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Integrable (checkerboardLocalScore D c x hx H U B p cbScalar h) (gaussianGraphLaw G D p) := by
  let K := ∑ j : c.SelectedEdge → Direction D, ‖c.selectedProduct j‖ ^ 2
  have hi := checkerboard_trace_integrable hD c x hx hsel H U B h hu hb
  refine ((hi.const_mul ((p : ℝ) ^ H.card)).mul_const K).mono'
    (measurable_cbScalar c x hx H U B h hu hb).aestronglyMeasurable ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z ho hr
  let A := gaussianGraphRows z
  let R := bornDefectRows A H h
  let Z := checkerboardInserted c x hx R B
  have hn : 0 ≤ checkerboardLocalScore D c x hx H U B p cbScalar h z :=
    mul_nonneg (checkerboard_squares_weight c x hx A H U B h hu)
      (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  rw [Real.norm_of_nonneg hn, checkerboardLocalScore, checkerboard_scalar_factor c x hx A H U B h hu hb,
    checkerboard_scalar_cancel (NeZero.ne D) c x hx H U B h hu z (ho U) (hr U)]
  have ht : 0 ≤ checkerboardTraceCharge c x hx H U B h z := sq_nonneg _
  have hs : Z.PosSemidef := checkerboard_active_insertion_psd c x hx R B hb
  refine mul_le_mul
    (mul_le_mul_of_nonneg_right (bornTiltWeight_le_history_count A H _ h (ho _)) ht)
    (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (mul_nonneg (by positivity) ht)
  exact cbDensityBound hs (c.selectedProduct j)

theorem checkerboard_matrix_le_squares (s : CheckerboardSquares I) (hw : 0 ≤ s.w) :
    cbMatrix s ≤ 2 * (cbTotal s + cbScalar s) := by
  rw [checkerboard_total_split]
  linarith only [checkerboard_pencil_nonneg s hw (1 / 2)]

theorem checkerboard_matrix_integrable (hD : 4 ≤ D) (hp : 1 < p) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V)
    (h : H → Fin p) (hu : x ∈ U) (hb : x ∈ B) :
    Integrable (checkerboardLocalScore D c x hx H U B p cbMatrix h) (gaussianGraphLaw G D p) := by
  have ht := (checkerboard_local_total (D := D) hp c x hx H U B hu hb h).1
  have hs := checkerboard_scalar_integrable hD hp c x hx hsel H U B h hu hb
  refine ((ht.add hs).const_mul 2).mono'
    (measurable_cbMatrix c x hx H U B h hu hb).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hw := checkerboard_squares_weight c x hx (gaussianGraphRows z) H U B h hu
  have hn : 0 ≤ checkerboardLocalScore D c x hx H U B p cbMatrix h z :=
    mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  rw [Real.norm_of_nonneg hn]
  exact checkerboard_matrix_le_squares _ hw

/-- Signed decomposition and the discriminant estimate on the actual
Gaussian graph, for every selected endpoint and all fixed histories. -/
theorem checkerboard_selected_squares (hD : 4 ≤ D) (hp : 1 < p) (c : Cut G) (x : V)
    (hx : x ∉ c.removed) (hsel : x ∈ c.selectedEndpoints) (H U B : Finset V)
    (hu : x ∈ U) (hb : x ∈ B) :
    let E := checkerboardLocalMean D c x hx H U B p
    checkerboardCutMean D c H U B p = E cbMatrix - 2 * E cbCross + E cbScalar ∧
    0 ≤ E cbMatrix ∧ 0 ≤ E cbScalar ∧ (E cbCross) ^ 2 ≤ E cbMatrix * E cbScalar := by
  exact checkerboard_site_squares hp c x hx H U B hu hb
    (fun h ↦ checkerboard_matrix_integrable hD hp c x hx hsel H U B h hu hb)
    (fun h ↦ checkerboard_scalar_integrable hD hp c x hx hsel H U B h hu hb)

end PEPSProofs.ReadoutBorn
