import PEPSProofs.CheckerboardWardMatrix

/-! Scalar charge before the spectator Haar average. A single identity
probe reads the trace difference. Its coefficient is traceless because
both incoming states have unit trace. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {V : Type} {p : ℕ} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cbWardScalarInput {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G D p) :=
  Matrix.partialTraceRight (cbWardDelta c x hx H U B h z)

def cbWardScalarScore (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (θ : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :=
  (6 * bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h) /
    cbWardDenom c x hx H U θ h z ^ 2 * (cbWardTrace c x hx H U h z - cbWardTrace c x hx H B h z) ^ 2

theorem cbWard_scalar_traceless (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    (ht : (cbWardActive c x hx H U h z).trace = 1) (hb : (cbWardActive c x hx H B h z).trace = 1) :
    (cbWardScalarInput c x hx H U B h z).trace = 0 := by
  have he := congrArg₂ (· - ·) ht hb
  rw [sub_self] at he
  refine Eq.trans ?_ he
  unfold cbWardScalarInput cbWardDelta cbWardActive cbWardInput checkerboardRootInputCoefficient
  rw [checkerboardChildMarginal_sub, Matrix.trace_transpose, Matrix.trace_transpose,
    Matrix.trace_partialTraceRight, Matrix.trace_partialTraceRight,
    Matrix.trace_partialTraceRight, Matrix.trace_sub]

theorem cbWard_scalar_size (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hk : cbWardRows c x = 6) (H U B : Finset V) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :
    (6 * bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h) *
      (∑ _ : Unit, ‖(1 : Matrix (Fin (cbWardRows c x)) (Fin (cbWardRows c x)) ℂ)‖ ^ 2 *
        ‖cbWardScalarInput c x hx H U B h z‖ ^ 2 / 36) =
      checkerboardInputScore c x hx H U B false h z := by
  have hn : ‖(1 : Matrix (Fin (cbWardRows c x)) (Fin (cbWardRows c x)) ℂ)‖ ^ 2 = 6 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
    simp [hk]
  simp only [Fintype.sum_unique, hn, cbWardScalarInput, cbWardDelta, checkerboardChildMarginal_sub,
    checkerboardChildMarginal_cutState, checkerboardInputScore, checkerboardInputEnergy,
    Bool.false_eq_true, ite_false, Cut.contactScalarMass]
  rw [show ∀ w q : ℝ, 6 * w * (6 * q / 36) = w * q by intros; ring]
  congr! 6

theorem cbWard_scalar_coordinate [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) :
    ((cbWardTrace c x hx H U h z - cbWardTrace c x hx H B h z : ℝ) : ℂ) =
      ((cbWardRows c x : ℝ) : ℂ) * (deletionRowOutput (cbWardScalarInput c x hx H U B h z)
        (checkerboardSliceSample c x hx (h ⟨x, hm⟩) (z x))).trace := by
  let d := c.fullDeletion x
  let A := bornDefectRows (gaussianGraphRows z) H h
  let K := d.cutState A U - d.cutState A B
  let X := checkerboardInsertion c x hx (activeGram A x)
  let e := ((c.rootSelectedNumberingAt x hx 6).prodCongr
    (Equiv.refl (c.OtherSelectedEdge x → Fin 6))).trans (c.splitSelectedFrontier x).symm
  have hr (W : Finset V) (hw : x ∈ W) :
      (cbWardTrace c x hx H W h z : ℂ) = (X (d.cutState A W)).trace := by
    have hp := checkerboard_active_insertion_psd c x hx A W hw
    exact Complex.ext rfl ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp hp.trace_nonneg).2)
  rw [Complex.ofReal_sub, hr U hu, hr B hb, ← Matrix.trace_sub, ← map_sub,
    ← Matrix.trace_submatrix_equiv e]
  have he : (X K).submatrix e e = _ := checkerboardInsertion_eq_sliceSample c x hx H U h hm hu z K
  rw [he, Matrix.trace_smul, Complex.real_smul, checkerboardBath_trace_eq_rowOutput (by positivity)]
  rfl

theorem cbWard_scalar_at_root (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (ho : (c.profile x).1 = 1) (ht : (c.profile x).2 = 0)
    (H U B : Finset V) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) :
    cbWardAtRoot c x hx H U B hm false hθ h (cbWardScalarScore c x hx H U B θ h) := by
  let : NeZero p := ⟨by omega⟩
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h, cbWard_inputs_ae_rows hp c x hx H B h] with z hd he
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  refine cbWard_root_square hp c x hx H U B hm hu hk false hθ h (cbWardScalarScore c x hx H U B θ h)
    z hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hw)
    (fun _ : Unit ↦ 1) (fun _ ↦ cbWardScalarInput c x hx H U B h z)
    (fun _ ↦ cbWard_scalar_traceless c x hx H U B h z hd.2.2.1 he.2.2.1)
    (cbWard_scalar_size c x hx hk H U B h z).le ?_
  refine ae_of_all _ fun a ↦ ?_
  have hq := congrArg Complex.normSq (cbWard_scalar_coordinate c x hx H U B hm hu hb h
    (cbWardReplace x z a))
  rw [Complex.normSq_ofReal, ← pow_two, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two,
    cbWard_replace_root, cbWardScalarInput, cbWard_delta_replace] at hq
  rw [cbWardScalarScore, cbWard_replace_born, hq, Fintype.sum_unique, Matrix.mul_one]
  rfl

theorem cbWard_scalar_score (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hu : x ∈ U) (hb : x ∈ B) (θ : ℝ) (h : H → Fin p) :
    Measurable (cbWardScalarScore c x hx H U B θ h) ∧
      ∀ z, 0 ≤ cbWardScalarScore c x hx H U B θ h z := by
  have ha (W) (hw : x ∈ W) : Measurable (cbWardTrace (D := 6) c x hx H W h) :=
    Complex.continuous_re.measurable.comp (measurable_cbTrace (measurable_cbDefect (D := 6) c x hx H W h hw))
  have hf : Measurable (cbWardReference (D := 6) (p := p) c x hx U) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_checkerboardInserted (D := 6) (p := p) c x hx U hu))
  have hd : Measurable (cbWardDenom c x hx H U θ h) :=
    (measurable_const.mul (ha U hu)).add (measurable_const.mul hf)
  refine ⟨?_, fun _ ↦ mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (bornTiltWeight_nonneg _ _ _ _))
    (sq_nonneg _)) (sq_nonneg _)⟩
  exact ((measurable_const.mul (measurable_gaussianGraph_bornTiltWeight H _ h)).div
    (hd.pow_const 2)).mul (((ha U hu).sub (ha B hb)).pow_const 2)

theorem cbWard_scalar_state {D : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (B : Finset V) (hb : x ∈ B) (hp : 0 < partialContraction A B) :
    let Z := checkerboardInserted c x hx A B
    Z.trace⁻¹ • Z = c.selectedState A B := by
  intro Z
  let e := c.splitSelectedFrontier (D := D) x
  have he : Z.submatrix e.symm e.symm = c.contactLocalOutput x hx A B := by
    dsimp only [Z, checkerboardInserted]
    rw [checkerboardInsertion_eq_rectangular c x hx A B hb, checkerboardChildMarginal_cutState]
    rfl
  have hc : ((c.fullDeletion x).cutGram A B).trace ≠ 0 := by
    intro h
    have hh := positive_cutTrace_of_contraction (c.fullDeletion x) A B hp
    rw [h, Complex.zero_re] at hh
    exact lt_irrefl _ hh
  have hs := c.selectedState_eq_contactLocalOutput x hx A B hb hc
  have hr : (c.selectedState A B).submatrix e.symm e.symm =
      (Z.trace⁻¹ • Z).submatrix e.symm e.symm := by
    have hsm : (Z.trace⁻¹ • Z).submatrix e.symm e.symm =
        Z.trace⁻¹ • Z.submatrix e.symm e.symm := rfl
    rw [hsm, ← Matrix.trace_submatrix_equiv e.symm Z, he]
    exact hs
  ext i j
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
    (congrArg (fun M ↦ M (e i) (e j)) hr).symm

theorem cbWard_scalar_factor (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hu : x ∈ U) (hb : x ∈ B) (θ : ℝ) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 p, cbWardMixedScore c x hx H U B false θ h z =
      1 / 6 * (cbWardScalarScore c x hx H U B θ h z *
        c.observedProfileEnergy (bornDefectRows (gaussianGraphRows z) H h) B) := by
  filter_upwards [cbWard_trace_positive_rows hp c x hx H U hu h,
    gaussianGraph_bornDefect_ae_pos (G := G) (by decide : 6 ≠ 0) (by omega : p ≠ 0) H h] with z hz hr
  let A := gaussianGraphRows z
  let R := bornDefectRows A H h
  let Z := checkerboardInserted c x hx R B
  have hs : (∑ j, Complex.normSq (checkerboardCoordinate c j (Z.trace⁻¹ • Z))) =
      c.observedProfileEnergy R B := by
    have hZ : Z.trace⁻¹ • Z = c.selectedState R B := cbWard_scalar_state c x hx R B hb (hr B)
    rw [hZ, Cut.observedProfileEnergy]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
  have hq := checkerboard_scalar_factor c x hx A H U B h hu hb
  dsimp only at hq
  rw [hs] at hq
  change cbWardKernel _ _ _ * cbScalar (checkerboardLocalSquares c x hx A H U B h) = _
  rw [hq]
  have halg (a b w d y E : ℝ) (ha : 0 < a) (hb' : 0 < b) :
      a * b / d ^ 2 * (w / (a * b) * y ^ 2 * E) = 1 / 6 * (6 * w / d ^ 2 * y ^ 2 * E) := by
    rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (mul_pos ha hb').ne']
    ring
  exact halg _ _ (bornTiltWeight A H (U \ (c.fullDeletion x).removed) h)
    (cbWardDenom c x hx H U θ h z) (cbWardTrace c x hx H U h z - cbWardTrace c x hx H B h z)
    (c.observedProfileEnergy R B) hz.1 hz.2

end PEPSProofs.ReadoutBorn
