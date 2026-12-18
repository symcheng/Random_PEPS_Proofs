import PEPSProofs.CheckerboardCurveInsertion

/-! Resample only the measured site. Keep the ordinary reference and the
chosen physical block coupled through the same Gaussian draw. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

private theorem cbCurve_partial {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix (I × J) (I × J) ℂ) :
    ‖Matrix.partialTraceRight A - Matrix.partialTraceRight B‖ ^ 2 =
      ‖Matrix.partialTraceRight (A - B)‖ ^ 2 := by
  have hd : Matrix.partialTraceRight (A - B) =
      Matrix.partialTraceRight A - Matrix.partialTraceRight B :=
    (Matrix.partialTraceRightLM (α := I) (β := J)).map_sub _ _
  rw [hd]

theorem cbCurve_input_size {d p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G d p) :
    bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
      ‖(cbWardActive c x hx H U h z - cbWardActive c x hx H B h z)ᵀ‖ ^ 2 =
        checkerboardInputScore c x hx H U B false h z := by
  have he : bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
      ‖cbWardScalarInput c x hx H U B h z‖ ^ 2 =
        checkerboardInputScore c x hx H U B false h z := by
    simp only [cbWardScalarInput, cbWardDelta, checkerboardChildMarginal_sub,
      checkerboardChildMarginal_cutState, checkerboardInputScore, checkerboardInputEnergy,
      Bool.false_eq_true, ite_false, Cut.contactScalarMass]
    congr! 6
  rw [← he]
  simp only [cbWardActive, cbWardInput, checkerboardRootInputCoefficient,
    Matrix.transpose_sub, Matrix.transpose_transpose, cbWardScalarInput, cbWardDelta,
    checkerboardChildMarginal_sub, cbCurve_partial]

theorem cbCurve_pull_of_price {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {ν : Measure Ω} {k p : ℕ} [NeZero p] (hk : k = 6) (s : Fin p)
    {F S D : Matrix I I ℂ} {C : ℝ}
    (hprice : let μ := law (Fin p × (Fin 6 × I))
      let g := fun a ↦ cbCurveRows S D (closedRowBlock s a) / cbWardRay 0 F F 0 a
      Integrable g μ ∧ (∫ a, g a ∂μ) ≤ C * ‖D‖ ^ 2)
    {w : ℝ} (hw : 0 ≤ w)
    (R : Ω → Sample (Fin p × (Fin k × I))) (hR : MeasurePreserving R ν (law _))
    (f : Ω → ℝ) (hf' : Measurable f) (he : ∀ a, 0 ≤ f a ∧ f a ≤
      w * cbCurveRows S D (closedRowBlock s (R a)) /
        (∑ u, gaussianProbeTrace (checkerboardRootRayBlocks (0 : Fin p) F F F 0 (1 - 0) 0 u)
          (closedRowBlock u (R a)))) :
    Integrable f ν ∧ (∫ a, f a ∂ν) ≤ C * (w * ‖D‖ ^ 2) := by
  subst k
  let G := fun a ↦ cbCurveRows S D (closedRowBlock s a) / cbWardRay 0 F F 0 a
  obtain ⟨hi, hb⟩ := hprice
  have hm : AEStronglyMeasurable G (Measure.map R ν) := by
    rw [hR.map_eq]
    exact hi.aestronglyMeasurable
  have heq := integral_map hR.measurable.aemeasurable hm
  rw [hR.map_eq] at heq
  have hh := (hR.integrable_comp_of_integrable hi).const_mul w
  have hl : ∀ᵐ a ∂ν, f a ≤ w * G (R a) := by
    refine ae_of_all _ fun a ↦ (he a).2.trans_eq ?_
    rw [mul_div_assoc]
    rfl
  have hint : Integrable f ν := by
    refine hh.mono' hf'.aestronglyMeasurable (hl.mono fun a ha ↦ ?_)
    exact (Real.norm_of_nonneg (he a).1).le.trans ha
  refine ⟨hint, (integral_mono_ae hint hh hl).trans ?_⟩
  change (∫ a, w * G (R a) ∂ν) ≤ _
  rw [integral_const_mul, ← heq, mul_left_comm C w]
  exact mul_le_mul_of_nonneg_left hb hw

theorem cbCurve_pull_rows {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    {ν : Measure Ω} {k : ℕ} (hk : k = 6) (s : Fin 2)
    (hrow : CheckerboardCurveTraceOne I 6) {F S D : Matrix I I ℂ}
    (hF : F.PosSemidef) (hf : F.trace = 1) (hS : S.PosSemidef) (hs : S.trace = 1)
    (hD : D.IsHermitian) (hd : D.trace = 0) {w : ℝ} (hw : 0 ≤ w)
    (R : Ω → Sample (Fin 2 × (Fin k × I))) (hR : MeasurePreserving R ν (law _))
    (f : Ω → ℝ) (hf' : Measurable f) (he : ∀ a, 0 ≤ f a ∧ f a ≤
      w * cbCurveRows S D (closedRowBlock s (R a)) /
        (∑ u, gaussianProbeTrace (checkerboardRootRayBlocks (0 : Fin 2) F F F 0 (1 - 0) 0 u)
          (closedRowBlock u (R a)))) :
    Integrable f ν ∧ (∫ a, f a ∂ν) ≤ cbCurveCost (‖S‖ ^ 2) hF * (w * ‖D‖ ^ 2) := by
  exact cbCurve_pull_of_price hk s
    (cbCurve_two_denominators s hrow hF hf hS hs hD hd) hw R hR f hf' he

theorem cbCurve_site_rows {p : ℕ} [NeZero p] (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) :
    let J := cbWardFresh c x
    let k := cbWardRows c x
    let u := h ⟨x, hm⟩
    let F := cbWardFull c x hx U z
    let S := cbCurvePath c x hx H U B s h z
    let D := cbWardActive c x hx H U h z - cbWardActive c x hx H B h z
    ∃ R : gaussianGraphSiteSample G 6 p x → Sample (Fin p × (Fin k × J)),
      MeasurePreserving R (gaussianGraphSiteLaw G 6 p x) (law _) ∧
      ∀ a, 0 ≤ cbCurveHalf c x hx H U B s h (cbWardReplace x z a) ∧
        cbCurveHalf c x hx H U B s h (cbWardReplace x z a) ≤
          bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h *
            cbCurveRows Sᵀ Dᵀ (closedRowBlock u (R a)) /
              (∑ v, gaussianProbeTrace (checkerboardRootRayBlocks (0 : Fin p) F F F 0 (1 - 0) 0 v)
                (closedRowBlock v (R a))) := by
  intro J k u F S D
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  obtain ⟨R, hR, hslice, he⟩ := cbWard_root_blocks c x hx H U hm hu 0 h z
  refine ⟨R, hR, fun a ↦ ?_⟩
  obtain ⟨hn, hl⟩ := cbCurve_half_rows c x hx H U B hs ho ht hm hu hb hi h (cbWardReplace x z a)
  refine ⟨hn, hl.trans_eq ?_⟩
  have ha (W : Finset V) : cbWardActive c x hx H W h (cbWardReplace x z a) =
      cbWardActive c x hx H W h z :=
    checkerboardRootInputCoefficient_congr_off_root c x hx _ _ W (cbWard_replace_defect x H h z a)
  have hr := he a
  simp only [cbWardDenom, zero_mul, sub_zero, one_mul, zero_add] at hr
  rw [cbWard_replace_born, cbCurvePath, ha U, ha B, cbWard_replace_root, hslice, hr,
    mul_div_cancel_left₀ _ (by simp [hk])]
  simp only [u, F, S, D, cbCurvePath, checkerboardRootRayBlocks, sub_zero, zero_smul,
    add_zero, ite_self]

theorem cbCurve_density_pair {I : Type*} [Fintype I] {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) :
    let S := (s • A + (1 - s) • B)ᵀ
    let D := (A - B)ᵀ
    S.PosSemidef ∧ S.trace = 1 ∧ D.IsHermitian ∧ D.trace = 0 := by
  intro S D
  refine ⟨((hA.smul hi.1).add (hB.smul (sub_nonneg.mpr hi.2))).transpose,
    ?_, (hA.isHermitian.sub hB.isHermitian).transpose, ?_⟩
  · simp only [S, Matrix.trace_transpose, Matrix.trace_add, Matrix.trace_smul,
      ha, hb, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [Matrix.trace_transpose, Matrix.trace_sub, ha, hb, sub_self]

theorem measurable_cbCurveHalf {D p : ℕ} (hu : x ∈ U) (hb : x ∈ B) (s : ℝ) (h : H → Fin p) :
    Measurable (cbCurveHalf (D := D) c x hx H U B s h) := by
  have ha := measurable_cbDefect (D := D) c x hx H U h hu
  have hd := measurable_cbDefect (D := D) c x hx H B h hb
  have hf : Measurable (cbWardReference (D := D) (p := p) c x hx U) := Complex.continuous_re.measurable.comp
    (measurable_cbTrace (measurable_checkerboardInserted (D := D) (p := p) c x hx U hu))
  have hu' := measurable_cbTrace ha
  have hb' := measurable_cbTrace hd
  have hr := (measurable_const.mul (Complex.continuous_re.measurable.comp hu') :
    Measurable (fun z ↦ s * cbWardTrace (D := D) c x hx H U h z)).add
      ((Complex.continuous_re.measurable.comp hb').const_mul (1 - s))
  unfold cbCurveHalf
  refine ((measurable_gaussianGraph_bornTiltWeight _ _ _).div (hf.mul (hr.pow_const 3))).mul
    (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  have hj {I Ω : Type} [MeasurableSpace Ω] [Fintype I] {Z : Ω → Matrix I I ℂ}
      (hZ : Measurable Z) (M : Matrix I I ℂ) : Measurable (fun z ↦ (Z z * M).trace) := by
    apply measurable_cbTrace
    apply Measurable.of_eval_matrix
    intro i k
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ ↦ (hZ.eval_matrix (i := i) (j := l)).mul_const _
  have ha' := hj ha (c.selectedProduct j)
  have hd' := hj hd (c.selectedProduct j)
  simp only [map_sub, Matrix.trace_sub]
  exact Complex.continuous_normSq.measurable.comp
    ((hb'.mul (ha'.sub hd')).sub ((hu'.sub hb').mul hd'))

theorem cbCurve_resample (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin 2)
    (hrow : CheckerboardCurveTraceOne (cbWardFresh c x) 6) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 2,
      Integrable (fun a ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z a))
        (gaussianGraphSiteLaw G 6 2 x) ∧
      cbWardRootMean x (cbCurveHalf c x hx H U B s h) z ≤
      cbCurveLocalCost c x hx H U B s h z * checkerboardInputScore c x hx H U B false h z := by
  filter_upwards [cbWard_inputs_ae c x hx H U h, cbWard_inputs_ae c x hx H B h] with z hz hy
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  obtain ⟨hS, hT, hD, hd⟩ := cbCurve_density_pair hz.1 hy.1 hz.2.2.1 hy.2.2.1 hi
  obtain ⟨R, hR, he⟩ := cbCurve_site_rows c x hx H U B hs ho ht hm hu hb hi h z
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  have hm' : Measurable (fun a : gaussianGraphSiteSample G 6 2 x ↦ cbWardReplace x z a) :=
    Measurable.of_uncurry_left (f := cbWardReplace (G := G) x) (cbWard_replace_preserving G x).measurable
  have hh := cbCurve_pull_rows hk (h ⟨x, hm⟩) hrow hz.2.1 hz.2.2.2 hS hT hD hd hw R hR
    (fun a ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z a))
    ((measurable_cbCurveHalf c x hx H U B hu hb s h).comp hm') he
  rw [Matrix.frobenius_norm_transpose] at hh
  rw [← cbCurve_input_size c x hx H U B, cbCurveLocalCost, cbCurvePath]
  exact hh

end PEPSProofs.ReadoutBorn
