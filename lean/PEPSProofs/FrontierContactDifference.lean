import PEPSProofs.FrontierContactMatrix
import PEPSProofs.FrontierEnergyIntegral
import PEPSProofs.FrontierInitialBound
import Mathlib.MeasureTheory.Function.L2Space

/-! The two exact terms in an active same-sample contact deletion. -/

open MeasureTheory Matrix
open scoped Matrix Kronecker ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

open FrontierTracelessBasis (Direction numberedObservable)

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

abbrev ContactOutput (c : Cut G) (x : V) (D : ℕ := 5) := (c.RootSelectedEdge x → Fin D) × (c.OtherSelectedEdge x → Fin D)

abbrev ContactCoordinate (c : Cut G) (x : V) (D : ℕ := 5) :=
  (Fin (c.profile x).1 → Direction D) × (c.OtherSelectedEdge x → Direction D)

def contactLocalOutput (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.ContactOutput x D) (c.ContactOutput x D) ℂ :=
  Matrix.tensorMapId (bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A))) (c.contactInput x hx A U)

def contactCoordinateLinear (c : Cut G) (x : V) (hx : x ∉ c.removed) (q : c.ContactCoordinate x D) :
    Matrix (c.ContactOutput x D) (c.ContactOutput x D) ℂ →ₗ[ℂ] ℂ :=
  let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl _)
  let H := numberedObservable q.1 ⊗ₖ indexedObservable q.2
  { toFun := fun Y ↦ (Y.submatrix e e * H).trace
    map_add' := fun Y Z ↦ by
      change (((Y.submatrix e e + Z.submatrix e e) * H)).trace = _
      rw [add_mul, Matrix.trace_add]
    map_smul' := fun a Y ↦ by
      change (((a • Y.submatrix e e) * H)).trace = _
      rw [Matrix.smul_mul, Matrix.trace_smul]
      rfl }

@[simp] theorem contactCoordinateLinear_apply (c : Cut G) (x : V) (hx : x ∉ c.removed) (q : c.ContactCoordinate x D)
    (Y : Matrix (c.ContactOutput x D) (c.ContactOutput x D) ℂ) :
    c.contactCoordinateLinear x hx q Y =
      let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl _)
      (Y.submatrix e e * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace := rfl

set_option maxHeartbeats 1200000 in
theorem selectedState_eq_contactLocalOutput (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) (hU : x ∈ U) (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let e := (c.splitSelectedFrontier x).symm
    let Z := c.contactLocalOutput x hx A U
    (c.selectedState A U).submatrix e e = Z.trace⁻¹ • Z := by
  dsimp only
  have h := c.selectedState_eq_bathChannel x hx A U hchild
  dsimp only at h
  rw [c.selectedRootBath_active x hx A U hU] at h
  exact h

def contactScalarWeight (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSamples G D p)
    (U U' : Finset V) : ℝ :=
  let A := gaussianGraphRows z
  let Y := c.contactLocalOutput x hx A U
  let Z := c.contactLocalOutput x hx A U'
  Complex.normSq ((Z.trace - Y.trace) / Z.trace)

def contactScalarEnergy (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSamples G D p)
    (U U' : Finset V) : ℝ :=
  c.contactScalarWeight x hx z U U' * c.observedProfileEnergy (gaussianGraphRows z) U

theorem integral_coordinate_sub_energy_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {F A B : Ω → ι → ℂ} {a b : ℝ} (hF : ∀ᵐ x ∂μ, F x = A x - B x)
    (hA : Measurable A) (hB : Measurable B)
    (hiA : Integrable (fun x ↦ ∑ j, Complex.normSq (A x j)) μ)
    (hiB : Integrable (fun x ↦ ∑ j, Complex.normSq (B x j)) μ)
    (ha : (∫ x, ∑ j, Complex.normSq (A x j) ∂μ) ≤ a)
    (hb : (∫ x, ∑ j, Complex.normSq (B x j) ∂μ) ≤ b) :
    (∫ x, ∑ j, Complex.normSq (F x j) ∂μ) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
  let lp (f : Ω → ι → ℂ) (x : Ω) := WithLp.toLp 2 (f x)
  have he (f : Ω → ι → ℂ) (x : Ω) :
      ‖lp f x‖ ^ 2 = ∑ j, Complex.normSq (f x j) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun j _ ↦ (Complex.normSq_eq_norm_sq (f x j)).symm)
  have hmem (f : Ω → ι → ℂ) (hm : Measurable f)
      (hi : Integrable (fun x ↦ ∑ j, Complex.normSq (f x j)) μ) : MemLp (lp f) 2 μ := by
    have hLp : Measurable (lp f) := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).measurable.comp hm
    exact (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mpr (by simpa only [he] using hi)
  have hlp : ∀ᵐ x ∂μ, lp F x = lp A x - lp B x := hF.mono (fun x hx ↦ by
    change WithLp.toLp 2 (F x) = _
    rw [hx, WithLp.toLp_sub])
  simpa only [he] using (integral_sq_norm_from_two_terms hlp (hmem A hA hiA) (hmem B hB hiB)
    (by simpa only [he] using ha) (by simpa only [he] using hb))

theorem normalizedCoordinate_sub {I : Type*} [Fintype I] (P : Matrix I I ℂ →ₗ[ℂ] ℂ)
    (Y Z : Matrix I I ℂ) (hY : Y.trace ≠ 0) (hZ : Z.trace ≠ 0) :
    P (Z.trace⁻¹ • Z - Y.trace⁻¹ • Y) =
      P (Z - Y) / Z.trace - ((Z.trace - Y.trace) / Z.trace) * P (Y.trace⁻¹ • Y) := by
  have h := deletion_projected_difference (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (Matrix.traceLinearMap I ℂ ℂ) P Z Y hZ hY
  simp only [deletionNormalize, LinearMap.id_apply, Matrix.traceLinearMap_apply,
    Matrix.trace_sub, smul_eq_mul] at h
  rw [h]
  simp_rw [div_eq_mul_inv]
  ring

theorem contactLocalOutput_trace_ne_zero (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U : Finset V) (hU : x ∈ U) (hparent : (c.cutGram A U).trace ≠ 0)
    (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    (c.contactLocalOutput x hx A U).trace ≠ 0 := by
  let Z := c.contactLocalOutput x hx A U
  have h := c.selectedState_eq_contactLocalOutput x hx A U hU hchild
  change (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm
    (c.splitSelectedFrontier x).symm = Z.trace⁻¹ • Z at h
  have htrace := congrArg Matrix.trace h
  rw [Matrix.trace_submatrix_equiv, c.selectedState_trace _ _ hparent, Matrix.trace_smul] at htrace
  intro hz
  change Z.trace = 0 at hz
  simp [hz] at htrace

private theorem trace_tensorMapId_bath_nonneg {I O B S : Type*}
    [Fintype I] [Fintype O] [Fintype B] [Fintype S]
    (L : Matrix (O × B) I ℂ) (T : Matrix (I × S) (I × S) ℂ) (hT : T.PosSemidef) :
    0 ≤ (Matrix.tensorMapId (bathChannel L) T).trace := by
  classical
  rw [trace_tensorMapId_eq_partialTrace]
  change 0 ≤ (Matrix.partialTraceRight (L * Matrix.partialTraceRight T * Lᴴ)).trace
  exact ((hT.partialTraceRight.mul_mul_conjTranspose_same L).partialTraceRight).trace_nonneg

set_option maxHeartbeats 900000 in
theorem contactLocalOutput_trace_nonneg (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) : 0 ≤ (c.contactLocalOutput x hx A U).trace := by
  let L := c.selectedRootRows x (c.activeRootChannelRows x hx A)
  let T := c.contactInput x hx A U
  have hT : T.PosSemidef := ((c.fullDeletion x).selectedState_posSemidef A U).submatrix _
  exact trace_tensorMapId_bath_nonneg L T hT

private theorem ofReal_re_eq_of_nonneg {t : ℂ} (ht : 0 ≤ t) : (t.re : ℂ) = t :=
  Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp ht).2)

set_option maxHeartbeats 1200000 in
theorem contactLocalOutput_trace_ofReal (c : Cut G) (x : V) (hx : x ∉ c.removed) (A : SiteRows G D p)
    (U : Finset V) : ((c.contactLocalOutput x hx A U).trace.re : ℂ) = (c.contactLocalOutput x hx A U).trace := by
  exact ofReal_re_eq_of_nonneg (c.contactLocalOutput_trace_nonneg x hx A U)

set_option maxHeartbeats 1200000 in
theorem measurable_contactLocalOutput (c : Cut G) (x : V) (hx : x ∉ c.removed) (U : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.contactLocalOutput x hx (gaussianGraphRows z) U) := by
  let L (z : gaussianGraphSamples G D p) :=
    c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))
  let T (z : gaussianGraphSamples G D p) := c.contactInput x hx (gaussianGraphRows z) U
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro u
    apply Measurable.of_eval
    intro i
    let o := (c.splitRootSelection x).symm (u.1, u.2.1)
    let j := c.rootLocalLabels x hx o i
    have h := ((measurable_pi_apply j).comp ((measurable_pi_apply u.2.2).comp
      ((measurable_pi_apply x).comp (measurable_gaussianGraphRows (G := G) (D := D) (p := p)))))
    exact measurable_const.mul (Complex.continuous_conj.measurable.comp h)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro u
    apply Measurable.of_eval
    intro i
    let e := (c.splitDeletionSelected (D := D) x hx).symm
    exact (measurable_pi_apply (e i)).comp ((measurable_pi_apply (e u)).comp
      ((c.fullDeletion x).measurable_gaussianSelectedState U))
  exact measurable_tensorMapId_bath L T hL hT

theorem contactCoordinateLinear_continuous (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (q : c.ContactCoordinate x D) : Continuous (c.contactCoordinateLinear x hx q) := by
  let e := (c.rootSelectedNumberingAt x hx D).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin D))
  change Continuous fun Y : Matrix (c.ContactOutput x D) (c.ContactOutput x D) ℂ ↦
    (Y.submatrix e e * (numberedObservable q.1 ⊗ₖ indexedObservable q.2)).trace
  fun_prop

end

end PEPSProofs.FrontierFive.Cut
