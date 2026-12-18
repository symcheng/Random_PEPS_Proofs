import PEPSProofs.CheckerboardRootHaarSpectatorTrace
import QICLean.Analysis.TraceMulBound

/-! Absolute integrability of the actual weighted cross summand, reduced
to the existing squared charges with the same retained denominator. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierParseval (readRight)
open FrontierFive.Cut (trace_tensorMapId_observable trace_tensorMapId_eq_partialTrace)

section Local

variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] {k : ℕ}

private theorem deletionJointOutput_eq_tensorMap (g : Sample (Fin k × I))
    (T : Matrix (I × S) (I × S) ℂ) :
    ∃ L : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
      (∀ A, L A = deletionRowOutput A g) ∧ deletionJointOutput T g = tensorMapId L T := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := fun A ↦ deletionRowOutput A g
      map_add' := by
        intro A B
        simp only [deletionRowOutput, Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := by
        intro a A
        simp only [deletionRowOutput, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        exact smul_comm _ _ _ }
  refine ⟨L, fun _ ↦ rfl, ?_⟩
  ext ⟨i, s⟩ ⟨j, t⟩
  rw [Matrix.tensorMapId_apply]
  have h := deletionJointOutput_block T g s t
  exact congrFun (congrFun h i) j

/-- The original joint Gaussian trace is exactly the retained-channel
trace of the fresh marginal. -/
theorem checkerboardDeletionJointOutput_trace_eq_rowOutput
    (g : Sample (Fin k × I)) (T : Matrix (I × S) (I × S) ℂ) :
    (deletionJointOutput T g).trace = (deletionRowOutput (partialTraceRight T) g).trace := by
  obtain ⟨L, hL, hT⟩ := deletionJointOutput_eq_tensorMap g T
  rw [hT, trace_tensorMapId_eq_partialTrace, hL]

private theorem checkerboardDeletionJointOutput_pairing_eq (g : Sample (Fin k × I))
    (T : Matrix (I × S) (I × S) ℂ) (H : Matrix (Fin k) (Fin k) ℂ) (F : Matrix S S ℂ) :
    (deletionJointOutput T g * (H ⊗ₖ F)).trace =
      (deletionRowOutput (readRight T F) g * H).trace := by
  obtain ⟨L, hL, hT⟩ := deletionJointOutput_eq_tensorMap g T
  rw [hT, trace_tensorMapId_observable, hL]

private theorem checkerboardDeletionJointOutput_posSemidef (g : Sample (Fin k × I))
    (T : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) : (deletionJointOutput T g).PosSemidef := by
  let E := deletionGaussianRows g ⊗ₖ (1 : Matrix S S ℂ)
  exact (hT.mul_mul_conjTranspose_same E).smul (inv_nonneg.mpr (Nat.cast_nonneg k))

private theorem checkerboardDeletionJointOutput_sub (g : Sample (Fin k × I))
    (T T' : Matrix (I × S) (I × S) ℂ) :
    deletionJointOutput (T - T') g = deletionJointOutput T g - deletionJointOutput T' g := by
  simp only [deletionJointOutput, deletionJointOutputFromRows, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

/-- A positive reference output has probe magnitude bounded by its
own trace times the norm of the product probe. -/
theorem checkerboardDeletion_positive_probe_norm_le (g : Sample (Fin k × I))
    (T : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef)
    (H : Matrix (Fin k) (Fin k) ℂ) (F : Matrix S S ℂ) :
    ‖(deletionRowOutput (readRight T F) g * H).trace‖ ≤
      ‖H ⊗ₖ F‖ * (deletionRowOutput (partialTraceRight T) g).trace.re := by
  have hb := (checkerboardDeletionJointOutput_posSemidef g T hT).norm_trace_mul_le (H ⊗ₖ F)
  rw [checkerboardDeletionJointOutput_pairing_eq, checkerboardDeletionJointOutput_trace_eq_rowOutput, mul_comm] at hb
  exact hb

private theorem signed_scalar_norm_le_same_denominator_squares (d m b' : ℂ)
    {z z₀ z' C w w' : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) (hz' : 0 ≤ z')
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hB : ‖b'‖ ≤ C * z') (hW : w * (z / z₀) = w') :
    |w * ((d * conj m * b').re / (z * z₀ * z'))| ≤
      (w' * C / 2) * (Complex.normSq (d / (z : ℂ)) + Complex.normSq (m / (z : ℂ))) := by
  by_cases h' : z' = 0
  · have hw' : 0 ≤ w' := hW ▸ mul_nonneg hw (div_nonneg hz.le hz₀.le)
    simp only [h', mul_zero, div_zero, abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hw' hC) (by norm_num))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hz'p : 0 < z' := lt_of_le_of_ne hz' (Ne.symm h')
  have hNum : |(d * conj m * b').re| ≤ ‖d‖ * ‖m‖ * (C * z') := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hB (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hAbs :
      |w * ((d * conj m * b').re / (z * z₀ * z'))| ≤
        w * ((‖d‖ * ‖m‖ * (C * z')) / (z * z₀ * z')) := by
    rw [abs_mul, abs_of_nonneg hw, abs_div, abs_of_nonneg (by positivity : 0 ≤ z * z₀ * z')]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum (by positivity)) hw
  have hScale :
      w * ((‖d‖ * ‖m‖ * (C * z')) / (z * z₀ * z')) =
        w' * C * (‖d / (z : ℂ)‖ * ‖m / (z : ℂ)‖) := by
    rw [← hW, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
    field_simp [hz.ne', hz₀.ne', h']
  refine hAbs.trans ?_
  rw [hScale]
  have hw' : 0 ≤ w' := hW ▸ mul_nonneg hw (div_nonneg hz.le hz₀.le)
  rw [← Complex.sq_norm, ← Complex.sq_norm]
  have hAM : ‖d / (z : ℂ)‖ * ‖m / (z : ℂ)‖ ≤
      (‖d / (z : ℂ)‖ ^ 2 + ‖m / (z : ℂ)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖d / (z : ℂ)‖ - ‖m / (z : ℂ)‖)]
  calc
    _ ≤ (w' * C) * ((‖d / (z : ℂ)‖ ^ 2 + ‖m / (z : ℂ)‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hAM (mul_nonneg hw' hC)
    _ = _ := by ring

/-- After replacing the exterior Born ratio by the actual parent ratio,
the absolute signed term is bounded using only the scalar squared
contrast under the retained denominator. -/
theorem checkerboardRectangularSignedTerm_dominate_scalar_charge {a a₀ b : ℕ}
    (g : Sample (Fin (a * b) × I)) (g₀ : Sample (Fin (a₀ * b) × I))
    (T T' T₀ : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) (hT' : T'.PosSemidef)
    (H : Matrix (Fin b) (Fin b) ℂ) (F : Matrix S S ℂ)
    (w w' : ℝ) (hw : 0 ≤ w)
    (hz : 0 < (deletionJointOutput T g).trace.re) (hz₀ : 0 < (deletionJointOutput T₀ g₀).trace.re)
    (hW : w * ((deletionJointOutput T g).trace.re / (deletionJointOutput T₀ g₀).trace.re) = w') :
    let C := ‖(FrontierHaar.bathLift a H) ⊗ₖ F‖
    let v := Complex.normSq
      ((deletionJointOutput (T - T') g).trace / ((deletionJointOutput T g).trace.re : ℂ))
    |w * checkerboardRectangularSignedTerm g g₀ T T' T₀ H F| ≤ w' * (C + C ^ 3) * (4 + v) := by
  intro C v
  let P := FrontierHaar.bathLift a H
  let z := (deletionJointOutput T g).trace.re
  let z' := (deletionJointOutput T' g).trace.re
  let z₀ := (deletionJointOutput T₀ g₀).trace.re
  let d := (deletionJointOutput (T - T') g).trace
  let m := (deletionRowOutput (readRight (T - T') F) g * P).trace
  let b' := (deletionRowOutput (readRight T' F) g * P).trace
  have hP : 0 ≤ C := norm_nonneg _
  have hz' : 0 ≤ z' :=
    (Complex.nonneg_iff.mp (checkerboardDeletionJointOutput_posSemidef g T' hT').trace_nonneg).1
  have hB : ‖b'‖ ≤ C * z' := by
    rw [show z' = (deletionRowOutput (partialTraceRight T') g).trace.re from
      congrArg Complex.re (checkerboardDeletionJointOutput_trace_eq_rowOutput g T')]
    exact checkerboardDeletion_positive_probe_norm_le g T' hT' P F
  have hM : ‖m‖ ≤ C * (z + z') := by
    have hDiff : m = (deletionRowOutput (readRight T F) g * P).trace - b' := by
      simp only [m, b', ← checkerboardDeletionJointOutput_pairing_eq, checkerboardDeletionJointOutput_sub,
        Matrix.sub_mul, Matrix.trace_sub]
    have hBound : ‖(deletionRowOutput (readRight T F) g * P).trace‖ ≤ C * z := by
      rw [show z = (deletionRowOutput (partialTraceRight T) g).trace.re from
        congrArg Complex.re (checkerboardDeletionJointOutput_trace_eq_rowOutput g T)]
      exact checkerboardDeletion_positive_probe_norm_le g T hT P F
    rw [hDiff]
    exact (norm_sub_le _ _).trans (by simpa only [mul_add] using add_le_add hBound hB)
  have hd : d.re = z - z' := by
    simp only [d, z, z', checkerboardDeletionJointOutput_sub, Matrix.trace_sub, Complex.sub_re]
  have hzpos : 0 < z := hz
  have hRatio : (z + z') / z ≤ 2 + ‖d / (z : ℂ)‖ := by
    have hr : (d / (z : ℂ)).re = d.re / z := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
    have hn := (Complex.abs_re_le_norm (d / (z : ℂ)))
    have hN := (neg_le_abs (d / (z : ℂ)).re).trans hn
    rw [hr, hd] at hN
    calc
      _ = 2 - (z - z') / z := by field_simp [hzpos.ne']; ring
      _ ≤ _ := by linarith only [hN]
  have hNorm : ‖m / (z : ℂ)‖ ≤ C * (2 + ‖d / (z : ℂ)‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzpos.le]
    exact (div_le_div_of_nonneg_right hM hzpos.le).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hRatio hP)
  have hSquare : Complex.normSq (m / (z : ℂ)) ≤ C ^ 2 * (8 + 2 * v) := by
    rw [← Complex.sq_norm]
    have hOne := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (by positivity))).mpr hNorm
    refine hOne.trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    dsimp only [v]
    rw [← Complex.sq_norm]
    nlinarith [sq_nonneg (‖d / (z : ℂ)‖ - 2)]
  have hw' : 0 ≤ w' := hW ▸ mul_nonneg hw (div_nonneg hz.le hz₀.le)
  have hSigned : checkerboardRectangularSignedTerm g g₀ T T' T₀ H F =
      (d * conj m * b').re / (z * z₀ * z') := by
    simp only [checkerboardRectangularSignedTerm, P, m, b', d, z, z', z₀,
      checkerboardDeletionJointOutput_trace_eq_rowOutput]
  rw [hSigned]
  refine (signed_scalar_norm_le_same_denominator_squares d m b' hzpos hz₀ hz' hw hP hB hW).trans ?_
  calc
    _ ≤ (w' * C / 2) * (v + C ^ 2 * (8 + 2 * v)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hSquare _) (by positivity)
    _ = w' * C * (v / 2) + w' * C ^ 3 * (4 + v) := by ring
    _ ≤ _ := by
      rw [mul_add w']
      ring_nf
      have hv : 0 ≤ v := Complex.normSq_nonneg _
      nlinarith only [mul_nonneg (mul_nonneg hw' hP) (show 0 ≤ 4 + v / 2 by positivity)]

end Local

section Graph

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private abbrev ActualActivity (c : Cut G) (x : V) := {U : Finset V // (checkerboardSpectatorCut c x).selectedEndpoints ⊆ U}
private abbrev FreshInput (c : Cut G) (x : V) (D : ℕ) := c.FreshEdge x → Fin D
private abbrev SpectatorInput (c : Cut G) (x : V) (D : ℕ) := c.OtherSelectedEdge x → Fin D
private abbrev JointInput (c : Cut G) (x : V) (D : ℕ) := FreshInput c x D × SpectatorInput c x D
private abbrev RetainedRows (c : Cut G) (x : V) (D : ℕ) := D ^ (c.profile x).2 * D ^ (c.profile x).1

private def inputOfRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) : Matrix (JointInput c x D) (JointInput c x D) ℂ :=
  checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState A U)

private theorem inputOfRows_posSemidef (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) : (inputOfRows c x hx A U).PosSemidef :=
  (((c.fullDeletion x).cutState_posSemidef A U).submatrix _).partialTraceRight

private def defectSample (H : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    gaussianGraphSamples G D p :=
  fun v ↦ if hv : v ∈ H then WithLp.toLp 2 (fun j ↦ z v ((h ⟨v, hv⟩, j.1.2), j.2)) else z v

private theorem defectSample_rows (H : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G D p) :
    gaussianGraphRows (defectSample H h z) = bornDefectRows (gaussianGraphRows z) H h := by
  funext v a i
  by_cases hv : v ∈ H
  · simp only [defectSample, bornDefectRows, dite_eq_left hv, gaussianGraphRows, coordinate_apply]
  · simp only [defectSample, bornDefectRows, dite_eq_right hv, gaussianGraphRows]

private theorem measurable_defectSample (H : Finset V) (h : H → Fin p) :
    Measurable (defectSample (G := G) (D := D) H h) := by
  apply Measurable.of_eval
  intro v
  by_cases hv : v ∈ H
  · simp only [defectSample, dite_eq_left hv]
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply ((h ⟨v, hv⟩, i.1.2), i.2)).comp
      ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply v))
  · simpa only [defectSample, dite_eq_right hv] using
      (measurable_pi_apply v : Measurable (fun z : gaussianGraphSamples G D p ↦ z v))

/-- Any measurable readout of Gaussian rows remains measurable after
the physical row selection of a fixed history. -/
theorem measurable_bornDefect_of_rows {Y : Type*} [MeasurableSpace Y]
    (F : SiteRows G D p → Y) (H : Finset V) (h : H → Fin p)
    (hF : Measurable (fun z ↦ F (gaussianGraphRows z))) :
    Measurable (fun z ↦ F (bornDefectRows (gaussianGraphRows z) H h)) := by
  simpa only [Function.comp_def, defectSample_rows] using
    hF.comp (measurable_defectSample (G := G) (D := D) H h)

/-- A sharp history is a measurable copying of Gaussian physical rows,
including when the cut traverses a measured site. -/
theorem measurable_bornDefect_selectedState (c : Cut G) (H U : Finset V) (h : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦
      c.selectedState (bornDefectRows (gaussianGraphRows z) H h) U) := by
  exact measurable_bornDefect_of_rows (fun A ↦ c.selectedState A U) H h
    (c.measurable_gaussianSelectedState (D := D) (p := p) U)

private theorem measurable_gaussianInputOfRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U : Finset V) : Measurable (fun z : gaussianGraphSamples G D p ↦ inputOfRows c x hx (gaussianGraphRows z) U) := by
  let d := c.fullDeletion x
  let e := (c.childMarginalIndex (D := D) x).trans (c.splitChildBoundary d x hx rfl).symm
  have hS := d.measurable_gaussianCutState (D := D) (p := p) U
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  change Measurable (fun z : gaussianGraphSamples G D p ↦
    ∑ t : c.OtherTracedEdge x → Fin D, (d.cutState (gaussianGraphRows z) U) (e (i, t)) (e (j, t)))
  exact Finset.measurable_fun_sum _ fun t _ ↦ (measurable_pi_apply (e (j, t))).comp
    ((measurable_pi_apply (e (i, t))).comp hS)

set_option maxHeartbeats 850000 in
private theorem measurable_defectInputOfRows (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U : Finset V) (h : H → Fin p) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ inputOfRows c x hx (bornDefectRows (gaussianGraphRows z) H h) U) := by
  let F (z : gaussianGraphSamples G D p) :=
    inputOfRows c x hx (gaussianGraphRows z) U
  have hF : Measurable F := measurable_gaussianInputOfRows c x hx U
  have hMap : Measurable (F ∘ defectSample (G := G) (D := D) H h) :=
    hF.comp (measurable_defectSample (G := G) (D := D) H h)
  have hEq : F ∘ defectSample (G := G) (D := D) H h =
      (fun z : gaussianGraphSamples G D p ↦
        inputOfRows c x hx (bornDefectRows (gaussianGraphRows z) H h) U) := by
    funext z
    simp only [Function.comp_apply, F, defectSample_rows]
  rw [← hEq]
  exact hMap

private theorem measurable_jointTrace_of {Ω I S : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype S] [DecidableEq S]
    {k : ℕ} {g : Ω → Sample (Fin k × I)} {T : Ω → Matrix (I × S) (I × S) ℂ}
    (hg : Measurable g) (hT : Measurable T) :
    Measurable (fun a ↦ (deletionJointOutput (T a) (g a)).trace) := by
  classical
  have hC (r : Fin k) (i : I) : Measurable (fun a ↦ coordinate (r, i) (g a)) := by
    have hc : Measurable (fun z : Sample (Fin k × I) ↦ coordinate (r, i) z) := by
      simp only [coordinate_apply]
      fun_prop
    exact hc.comp hg
  have hProbe (i j : I) : Measurable (fun a ↦ gaussianProbeMatrix (g a) i j) := by
    simp only [gaussianProbeMatrix_apply, gaussianSiteEntry]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun r _ ↦
      (hC r i).mul (Complex.continuous_conj.measurable.comp (hC r j)))
  have hTrace : (fun a : Ω ↦ (deletionJointOutput (T a) (g a)).trace) =
      fun a ↦ ((partialTraceRight (T a))ᵀ * gaussianProbeMatrix (g a)).trace :=
    funext fun a ↦ deletionJointOutput_trace (T a) (g a)
  rw [hTrace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.partialTraceRight_apply]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (Finset.measurable_fun_sum _ fun s _ ↦ (measurable_pi_apply (i, s)).comp
      ((measurable_pi_apply (j, s)).comp hT)).mul (hProbe j i)

/-- The scalar retained-denominator charge of the actual deletion. -/
def checkerboardActualRetainedScalarCharge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U U' : Finset V) (h : H → Fin p) (s : Fin p) (z : gaussianGraphSamples G D p) : ℝ :=
  let g := checkerboardSliceSample c x hx s (z x)
  let B := bornDefectRows (gaussianGraphRows z) H h
  let T := inputOfRows c x hx B U
  let T' := inputOfRows c x hx B U'
  Complex.normSq ((deletionJointOutput (T - T') g).trace / ((deletionJointOutput T g).trace.re : ℂ))

private theorem measurable_jointScalarCharge_of {Ω I S : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype S]
    [DecidableEq S] {k : ℕ} {g : Ω → Sample (Fin k × I)} {T T' : Ω → Matrix (I × S) (I × S) ℂ}
    (hg : Measurable g) (hT : Measurable T) (hT' : Measurable T') :
    Measurable (fun z ↦ Complex.normSq
      ((deletionJointOutput (T z - T' z) (g z)).trace /
        ((deletionJointOutput (T z) (g z)).trace.re : ℂ))) := by
  have hDiff : Measurable (fun z ↦ T z - T' z) := by
    apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT'))
  have hDen := Complex.continuous_ofReal.measurable.comp
    (Complex.continuous_re.measurable.comp (measurable_jointTrace_of hg hT))
  have hNum := measurable_jointTrace_of hg hDiff
  exact Complex.continuous_normSq.measurable.comp (hNum.div hDen)

set_option maxHeartbeats 1650000 in
theorem measurable_checkerboardActualRetainedScalarCharge (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U U' : Finset V) (h : H → Fin p) (s : Fin p) :
    Measurable (checkerboardActualRetainedScalarCharge (D := D) c x hx H U U' h s) := by
  exact measurable_jointScalarCharge_of
    ((checkerboardSliceSample_measurePreserving (D := D) c x hx s).measurable.comp (measurable_pi_apply x))
    (measurable_defectInputOfRows (D := D) c x hx H U h)
    (measurable_defectInputOfRows (D := D) c x hx H U' h)

set_option maxHeartbeats 1650000 in
theorem activeInsertion_trace_real_ratio (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hxU : x ∈ U) :
    (checkerboardInsertion c x hx (activeGram A x) ((c.fullDeletion x).cutState A U)).trace.re =
      (c.cutGram A U).trace.re / ((c.fullDeletion x).cutGram A U).trace.re := by
  classical
  let d := c.fullDeletion x
  let hd : d.removed = insert x c.removed := rfl
  let e := (c.splitBoundary (D := D)).symm
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  have hTrace :
      (checkerboardInsertion c x hx (activeGram A x) (d.cutState A U)).trace =
        (c.cutGram A U).trace / (d.cutGram A U).trace := by
    change (partialTraceRight ((c.glueKernel d x hx hd (activeGram A x) (d.cutState A U)).submatrix e e)).trace = _
    rw [Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv e, Cut.cutState, c.glueKernel_smul d x hx hd]
    rw [← show c.cutGram A U = c.glueKernel d x hx hd (activeGram A x) (d.cutGram A U) by
        simpa only [activityOperators, hxU, ite_true] using c.cutGram_glue d x hx hd A U, Matrix.trace_smul]
    exact mul_comm _ _
  have hr (d : Cut G) : ((d.cutGram A U).trace.re : ℂ) = (d.cutGram A U).trace :=
    Complex.ext rfl (by simp only [Complex.ofReal_im,
      (Complex.nonneg_iff.mp (d.cutGram_posSemidef A U).trace_nonneg).2])
  nth_rw 1 [hTrace, ← hr c, ← hr d]
  simp only [← Complex.ofReal_div, Complex.ofReal_re]
  rfl

theorem positive_cutTrace_of_contraction (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (hA : 0 < partialContraction A U) : 0 < (c.cutGram A U).trace.re := by
  have hn := Cut.cutGram_trace_ne_zero_of_partialContraction_pos A U hA c
  have hp := Complex.nonneg_iff.mp (c.cutGram_posSemidef A U).trace_nonneg
  refine lt_of_le_of_ne hp.1 ?_
  intro hz
  exact hn (Complex.ext (by simpa only [Complex.zero_re] using hz.symm)
    (by simpa only [Complex.zero_im] using hp.2.symm))

theorem bornTiltWeight_le_history_count [NeZero p] (A : SiteRows G D p) (H U : Finset V)
    (h : H → Fin p) (hPos : 0 < partialContraction A U) :
    bornTiltWeight A H U h ≤ (p : ℝ) ^ H.card := by
  have hI : bornHistoryMass A H U h ≤ 1 := by
    rw [← sum_bornHistoryMass A (NeZero.ne p) H U hPos.ne']
    exact Finset.single_le_sum (fun y _ ↦ bornHistoryMass_nonneg A H U y) (Finset.mem_univ h)
  exact (div_le_iff₀ (pow_pos (by exact_mod_cast NeZero.pos p) _)).mp hI |>.trans_eq (one_mul _)

set_option maxHeartbeats 2200000 in
/-- The actual measured-root weighted signed term is dominated by a
deterministic constant times the retained scalar squared charge. No
inverse moment of the full readout enters this reduction. -/
theorem checkerboardWeightedGraphSignedTerm_dominate_actual_scalar [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p)
    (hxH : x ∈ H) (U U' : ActualActivity c x) (hxU : x ∈ U.val)
    (q : c.ContactCoordinate x D) (z : gaussianGraphSamples G D p)
    (hOrd : ∀ W, 0 < partialContraction (gaussianGraphRows z) W)
    (hBorn : ∀ W, 0 < partialContraction (bornDefectRows (gaussianGraphRows z) H h) W) :
    let s := h ⟨x, hxH⟩
    let C := ‖(FrontierHaar.bathLift (D ^ (c.profile x).2) (numberedObservable q.1)) ⊗ₖ indexedObservable q.2‖
    |checkerboardWeightedGraphSignedTerm c x hx H h U U' q z| ≤
      ((p : ℝ) ^ H.card * (C + C ^ 3)) * (4 + checkerboardActualRetainedScalarCharge c x hx H U.val U'.val h s z) := by
  intro s C
  let d := c.fullDeletion x
  let A := gaussianGraphRows z
  let B := bornDefectRows A H h
  let T := inputOfRows c x hx B U.val
  let T' := inputOfRows c x hx B U'.val
  let T₀ := inputOfRows c x hx A U.val
  let g := checkerboardSliceSample c x hx s (z x)
  let g₀ := checkerboardFullSample c x hx (z x)
  let b := (deletionJointOutput T g).trace.re
  let b₀ := (deletionJointOutput T₀ g₀).trace.re
  let k := (RetainedRows c x D : ℝ)
  let w := bornTiltWeight A H (U.val \ d.removed) h
  let w' := bornTiltWeight A H (U.val \ c.removed) h
  let e := (c.cutGram B U.val).trace.re
  let e₀ := (c.cutGram A U.val).trace.re
  let e' := (d.cutGram B U.val).trace.re
  let e₀' := (d.cutGram A U.val).trace.re
  have he : 0 < e := positive_cutTrace_of_contraction c B U.val (hBorn U.val)
  have he₀ : 0 < e₀ := positive_cutTrace_of_contraction c A U.val (hOrd U.val)
  have he' : 0 < e' := positive_cutTrace_of_contraction d B U.val (hBorn U.val)
  have he₀' : 0 < e₀' := positive_cutTrace_of_contraction d A U.val (hOrd U.val)
  have hk : 0 < k := by
    have hD := NeZero.pos D
    dsimp only [k, RetainedRows]
    positivity
  have hProbe (T : Matrix (JointInput c x D) (JointInput c x D) ℂ)
      {n : ℕ} (g' : Sample (Fin n × FreshInput c x D)) :
      (deletionJointOutput T g').trace.re = gaussianProbeTrace (partialTraceRight T)ᵀ g' := by
    rw [deletionJointOutput_trace, gaussianProbeTrace]
  have hRaw := checkerboardGraphRoot_fullSlice_normalized_traces c x hx H U.val h hxH hxU z (d.cutState B U.val)
  have hRaw₀ := checkerboardGraphRoot_fullSlice_normalized_traces c x hx H U.val h hxH hxU z (d.cutState A U.val)
  dsimp only at hRaw hRaw₀
  have hT : (checkerboardInsertion c x hx (activeGram B x) (d.cutState B U.val)).trace.re = k * b := by
    rw [hRaw.1]
    exact congrArg (k * ·) (hProbe T g).symm
  have hT₀ : (checkerboardInsertion c x hx (activeGram A x) (d.cutState A U.val)).trace.re = k * b₀ := by
    rw [hRaw₀.2]
    exact congrArg (k * ·) (hProbe T₀ g₀).symm
  have hbEq : k * b = e / e' := hT.symm.trans (activeInsertion_trace_real_ratio c x hx B U.val hxU)
  have hb₀Eq : k * b₀ = e₀ / e₀' := hT₀.symm.trans (activeInsertion_trace_real_ratio c x hx A U.val hxU)
  have hb : 0 < b := by
    have hpos : 0 < k * b := by rw [hbEq]; exact div_pos he he'
    exact (mul_pos_iff_of_pos_left hk).1 hpos
  have hb₀ : 0 < b₀ := by
    have hpos : 0 < k * b₀ := by rw [hb₀Eq]; exact div_pos he₀ he₀'
    exact (mul_pos_iff_of_pos_left hk).1 hpos
  have hW : w * (b / b₀) = w' := by
    have hDiv : b / b₀ = (e / e') / (e₀ / e₀') := by
      rw [← hbEq, ← hb₀Eq, mul_div_mul_left _ _ hk.ne']
    have hwEq : w = e' / e₀' := partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) d A B U.val
    have hw'Eq : w' = e / e₀ := partialContraction_ratio_eq_cutGram_trace_ratio (NeZero.ne D) c A B U.val
    rw [hwEq, hw'Eq, hDiv]
    field_simp [he'.ne', he₀'.ne', he₀.ne']
  have hTerm : checkerboardWeightedGraphSignedTerm c x hx H h U U' q z = w *
      checkerboardRectangularSignedTerm g g₀ T T' T₀ (numberedObservable q.1) (indexedObservable q.2) := by
    exact congrArg (w * ·) (checkerboardGraphSignedTerm_eq_sliceSample c x hx H U.val h hxH hxU z
      (d.cutState B U.val) (d.cutState B U'.val) (d.cutState A U.val) q)
  rw [hTerm]
  have hMajor := checkerboardRectangularSignedTerm_dominate_scalar_charge g g₀ T T' T₀
    (inputOfRows_posSemidef c x hx B U.val) (inputOfRows_posSemidef c x hx B U'.val)
    (numberedObservable q.1) (indexedObservable q.2) w w'
    (bornTiltWeight_nonneg _ _ _ _) hb hb₀ hW
  refine hMajor.trans ?_
  have hBound : w' ≤ (p : ℝ) ^ H.card :=
    bornTiltWeight_le_history_count A H (U.val \ c.removed) h (hOrd _)
  have hC : 0 ≤ C + C ^ 3 := by positivity
  have hV : 0 ≤ checkerboardActualRetainedScalarCharge c x hx H U.val U'.val h s z :=
    Complex.normSq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBound hC)
    (add_nonneg (by norm_num) hV)

open scoped Matrix.Norms.Frobenius in
private theorem scalarCharge_inputNorm_le_four {I S : Type*} [Fintype I] [Fintype S]
    (T T' : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) (hT' : T'.PosSemidef)
    (hTr : T.trace = 1) (hTr' : T'.trace = 1) :
    (∑ j : I × I, Complex.normSq (partialTraceRight (T - T') j.1 j.2)) ≤ 4 := by
  classical
  have h₁ : ‖partialTraceRight T‖ ≤ 1 := by
    simpa only [frobeniusNormSq, Real.sqrt_sq (norm_nonneg _), Matrix.trace_partialTraceRight, hTr,
      Complex.one_re] using checkerboard_sqrt_frobeniusNormSq_le_trace _ hT.partialTraceRight
  have h₂ : ‖partialTraceRight T'‖ ≤ 1 := by
    simpa only [frobeniusNormSq, Real.sqrt_sq (norm_nonneg _), Matrix.trace_partialTraceRight, hTr',
      Complex.one_re] using checkerboard_sqrt_frobeniusNormSq_le_trace _ hT'.partialTraceRight
  have hSub : partialTraceRight (T - T') = partialTraceRight T - partialTraceRight T' := by
    ext i j
    simp only [Matrix.partialTraceRight_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type]
  simp only [Complex.normSq_eq_norm_sq]
  rw [← Matrix.frobenius_norm_sq_eq_sum, hSub]
  have hBound : ‖partialTraceRight T - partialTraceRight T'‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
  have hSq := (sq_le_sq₀ (norm_nonneg (partialTraceRight T - partialTraceRight T')) (by norm_num : 0 ≤ (2 : ℝ))).mpr hBound
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hSq

set_option maxHeartbeats 2400000 in
/-- The same scalar charge estimate applies to a full set of physical
rows and to a measured slice. The exterior fixes both input states. -/
theorem checkerboard_sample_scalar_integrable [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U U' : Finset V) (h : H → Fin p)
    {k : ℕ} (hk : 2 < k)
    {sample : gaussianGraphSiteSample G D p x → Sample (Fin k × (c.FreshEdge x → Fin D))}
    (hMap : MeasurePreserving sample (gaussianGraphSiteLaw G D p x)
      (law (Fin k × (c.FreshEdge x → Fin D)))) :
    Integrable (fun z : gaussianGraphSamples G D p ↦
      let B := bornDefectRows (gaussianGraphRows z) H h
      let T := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState B U)
      let T' := checkerboardChildMarginal c x hx ((c.fullDeletion x).cutState B U')
      Complex.normSq ((deletionJointOutput (T - T') (sample (z x))).trace /
        ((deletionJointOutput T (sample (z x))).trace.re : ℂ))) (gaussianGraphLaw G D p) := by
  classical
  let μ := gaussianGraphLaw G D p
  let ν := gaussianGraphOutsideLaw G D p x
  let η := gaussianGraphSiteLaw G D p x
  let E := gaussianGraphSplit G D p x
  let B (z : gaussianGraphSamples G D p) := bornDefectRows (gaussianGraphRows z) H h
  let T (z : gaussianGraphSamples G D p) := inputOfRows c x hx (B z) U
  let T' (z : gaussianGraphSamples G D p) := inputOfRows c x hx (B z) U'
  let f (z : gaussianGraphSamples G D p) := Complex.normSq
    ((deletionJointOutput (T z - T' z) (sample (z x))).trace /
      ((deletionJointOutput (T z) (sample (z x))).trace.re : ℂ))
  let K := (((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * 4
  have hE := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) x).symm E
  have hf : Measurable f := measurable_jointScalarCharge_of
    (hMap.measurable.comp (measurable_pi_apply x))
    (measurable_defectInputOfRows (D := D) c x hx H U h)
    (measurable_defectInputOfRows (D := D) c x hx H U' h)
  have hA : ∀ᵐ z ∂μ, (T z).trace = 1 ∧ (T' z).trace = 1 := by
    filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz
    exact ⟨(checkerboardChildMarginal_density c x hx (B z) U
      (Cut.cutGram_trace_ne_zero_of_partialContraction_pos (B z) U (hz U) (c.fullDeletion x))).2,
      (checkerboardChildMarginal_density c x hx (B z) U'
      (Cut.cutGram_trace_ne_zero_of_partialContraction_pos (B z) U' (hz U') (c.fullDeletion x))).2⟩
  have hProd : ∀ᵐ v ∂ν.prod η, (T (E.symm v)).trace = 1 ∧ (T' (E.symm v)).trace = 1 :=
    hE.quasiMeasurePreserving.ae hA
  have hOutside (r : gaussianGraphOutsideSamples G D p x) (a : gaussianGraphSiteSample G D p x)
      (U₁ : Finset V) : inputOfRows c x hx (B (E.symm (r, a))) U₁ =
        inputOfRows c x hx (B (E.symm (r, 0))) U₁ := by
    apply checkerboardChildMarginal_congr_off_root
    intro v hv
    have hEq : E.symm (r, a) v = E.symm (r, (0 : gaussianGraphSiteSample G D p x)) v :=
      (splitFreshVertex_symm_off_root x (r, a) ⟨v, hv⟩).trans
        (splitFreshVertex_symm_off_root x (r, (0 : gaussianGraphSiteSample G D p x)) ⟨v, hv⟩).symm
    have hRows : gaussianGraphRows (E.symm (r, a)) v = gaussianGraphRows (E.symm (r, 0)) v := by
      funext j i
      simp only [gaussianGraphRows, hEq]
    funext j
    simp only [B, bornDefectRows, hRows]
  have hCond : ∀ᵐ r ∂ν, Integrable (fun a ↦ f (E.symm (r, a))) η ∧
      (∫ a, f (E.symm (r, a)) ∂η) ≤ K := by
    filter_upwards [Measure.ae_ae_of_ae_prod hProd] with r hr
    obtain ⟨a, hTa, hTa'⟩ := hr.exists
    let Tᵣ := T (E.symm (r, 0))
    let T'ᵣ := T' (E.symm (r, 0))
    have hTᵣ : Tᵣ.PosSemidef := inputOfRows_posSemidef _ _ _ _ _
    have hT'ᵣ : T'ᵣ.PosSemidef := inputOfRows_posSemidef _ _ _ _ _
    have hTr : Tᵣ.trace = 1 :=
      (congrArg Matrix.trace (hOutside r a U)).symm.trans hTa
    have hTr' : T'ᵣ.trace = 1 :=
      (congrArg Matrix.trace (hOutside r a U')).symm.trans hTa'
    let fᵣ (g : Sample (Fin k × FreshInput c x D)) :=
      Complex.normSq ((deletionJointOutput (Tᵣ - T'ᵣ) g).trace / ((deletionJointOutput Tᵣ g).trace.re : ℂ))
    have hLocal := (deletion_scalar_joint_bound hk Tᵣ T'ᵣ hTᵣ hTr hTr').2
    have hEq (a : gaussianGraphSiteSample G D p x) : f (E.symm (r, a)) = fᵣ (sample a) := by
      change Complex.normSq
        ((deletionJointOutput (T (E.symm (r, a)) - T' (E.symm (r, a)))
          (sample (E.symm (r, a) x))).trace /
          ((deletionJointOutput (T (E.symm (r, a)))
            (sample (E.symm (r, a) x))).trace.re : ℂ)) = _
      have hFull := splitFreshVertex_symm_root x (r, a)
      have h₁ : T (E.symm (r, a)) = Tᵣ := hOutside r a U
      have h₂ : T' (E.symm (r, a)) = T'ᵣ := hOutside r a U'
      rw [h₁, h₂]
      exact congrArg fᵣ (congrArg sample hFull)
    simp_rw [hEq]
    refine ⟨hMap.integrable_comp_of_integrable hLocal.1, ?_⟩
    rw [← integral_map hMap.aemeasurable (measurable_deletion_scalar_joint Tᵣ T'ᵣ).aestronglyMeasurable, hMap.map_eq]
    refine hLocal.2.trans (mul_le_mul_of_nonneg_left (scalarCharge_inputNorm_le_four Tᵣ T'ᵣ hTᵣ hT'ᵣ hTr hTr') ?_)
    have hk' : (2 : ℝ) < k := by exact_mod_cast hk
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hProdInt : Integrable (fun q ↦ f (E.symm q)) (ν.prod η) :=
    (integral_fresh_site_bound ν η (hf.comp E.symm.measurable).aestronglyMeasurable
      (fun _ ↦ Complex.normSq_nonneg _) (integrable_const K) hCond).1
  exact (hE.integrable_comp_emb E.symm.measurableEmbedding).mp hProdInt

set_option maxHeartbeats 1550000 in
/-- The retained scalar squared charge is integrable on the actual
Gaussian graph. The exterior fixes both input states and the retained
rows have their original standard Gaussian law. -/
theorem checkerboardActualRetainedScalarCharge_integrable [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U U' : Finset V) (h : H → Fin p) (s : Fin p)
    (hk : 2 < RetainedRows c x D) :
    Integrable (checkerboardActualRetainedScalarCharge c x hx H U U' h s) (gaussianGraphLaw G D p) := by
  exact checkerboard_sample_scalar_integrable c x hx H U U' h hk
    (checkerboardSliceSample_measurePreserving c x hx s)

set_option maxHeartbeats 1550000 in
theorem measurable_checkerboardWeightedGraphSignedTerm_measured [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hxH : x ∈ H)
    (U U' : ActualActivity c x) (hxU : x ∈ U.val) (q : c.ContactCoordinate x D) :
    Measurable (checkerboardWeightedGraphSignedTerm c x hx H h U U' q) := by
  let d := c.fullDeletion x
  let s := h ⟨x, hxH⟩
  let g (z : gaussianGraphSamples G D p) := checkerboardSliceSample c x hx s (z x)
  let g₀ (z : gaussianGraphSamples G D p) := checkerboardFullSample c x hx (z x)
  let T (z : gaussianGraphSamples G D p) := inputOfRows c x hx (bornDefectRows (gaussianGraphRows z) H h) U.val
  let T' (z : gaussianGraphSamples G D p) := inputOfRows c x hx (bornDefectRows (gaussianGraphRows z) H h) U'.val
  let T₀ (z : gaussianGraphSamples G D p) := inputOfRows c x hx (gaussianGraphRows z) U.val
  let w (z : gaussianGraphSamples G D p) := bornTiltWeight (gaussianGraphRows z) H (U.val \ d.removed) h
  have hg : Measurable g := (checkerboardSliceSample_measurePreserving c x hx s).measurable.comp (measurable_pi_apply x)
  have hg₀ : Measurable g₀ := (checkerboardFullSample_measurePreserving c x hx).measurable.comp (measurable_pi_apply x)
  have hT : Measurable T := measurable_defectInputOfRows c x hx H U.val h
  have hT' : Measurable T' := measurable_defectInputOfRows c x hx H U'.val h
  have hT₀ : Measurable T₀ := measurable_gaussianInputOfRows c x hx U.val
  have hW : Measurable w := measurable_gaussianGraph_bornTiltWeight H (U.val \ d.removed) h
  have hEq : checkerboardWeightedGraphSignedTerm c x hx H h U U' q =
      fun z ↦ w z * checkerboardRectangularSignedTerm (g z) (g₀ z) (T z) (T' z) (T₀ z)
        (numberedObservable q.1) (indexedObservable q.2) := by
    funext z
    let A := gaussianGraphRows z
    let B := bornDefectRows A H h
    exact congrArg (w z * ·) (checkerboardGraphSignedTerm_eq_sliceSample c x hx H U.val h hxH hxU z
      (d.cutState B U.val) (d.cutState B U'.val) (d.cutState A U.val) q)
  rw [hEq]
  exact hW.mul (measurable_checkerboardRectangularSignedTerm _ _ hg hg₀ hT hT' hT₀)

set_option maxHeartbeats 1100000 in
/-- The original true-prefix weighted signed deletion summand is
absolutely integrable for the actual measured-root Gaussian model.
The only local row-count requirement is more than two retained rows. -/
theorem checkerboardWeightedGraphSignedTerm_integrable_measured [NeZero D] [NeZero p]
    (c : Cut G) (x : V) (hx : x ∉ c.removed) (H : Finset V) (h : H → Fin p) (hxH : x ∈ H)
    (U U' : ActualActivity c x) (hxU : x ∈ U.val) (q : c.ContactCoordinate x D)
    (hp : 1 < p) (hk : 2 < RetainedRows c x D) :
    Integrable (checkerboardWeightedGraphSignedTerm c x hx H h U U' q) (gaussianGraphLaw G D p) := by
  let s := h ⟨x, hxH⟩
  let C := ‖(FrontierHaar.bathLift (D ^ (c.profile x).2) (numberedObservable q.1)) ⊗ₖ indexedObservable q.2‖
  let K := (p : ℝ) ^ H.card * (C + C ^ 3)
  have hCharge := checkerboardActualRetainedScalarCharge_integrable c x hx H U.val U'.val h s hk
  have hMeas := measurable_checkerboardWeightedGraphSignedTerm_measured c x hx H h hxH U U' hxU q
  refine (((integrable_const (4 : ℝ)).add hCharge).const_mul K).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (NeZero.ne p) H h] with z hz hz'
  rw [Real.norm_eq_abs]
  exact checkerboardWeightedGraphSignedTerm_dominate_actual_scalar c x hx H h hxH U U' hxU q z hz hz'

end Graph

end PEPSProofs.ReadoutBorn
