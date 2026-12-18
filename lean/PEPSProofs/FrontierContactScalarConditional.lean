import PEPSProofs.FrontierContactDifference

/-! The same-sample scalar charge for an actual Gaussian contact deletion. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix Kronecker ComplexConjugate ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

section Conditional

variable {Ω I S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
variable [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] {k : ℕ}

/-- The conditional scalar uses the same fresh-site Gaussian and the same
reference density as the normalized matrix insertion. -/
def gaussianScalarWeight (T R : Matrix (I × S) (I × S) ℂ) (g : Sample (Fin k × I)) : ℝ :=
  Complex.normSq ((deletionJointOutput (T - R) g).trace / ((deletionJointOutput T g).trace.re : ℂ))

def gaussianScalarMass (T R : Matrix (I × S) (I × S) ℂ) : ℝ :=
  ∑ j : I × I, Complex.normSq (Matrix.partialTraceRight (T - R) j.1 j.2)

omit [DecidableEq I] in
private theorem measurable_contact_trace (T : Ω → Matrix (I × S) (I × S) ℂ) (hT : Measurable T) :
    Measurable (fun q : Ω × Sample (Fin k × I) => (deletionJointOutput (T q.1) q.2).trace) := by
  have hEntry (i j : I) (s : S) : Measurable
      (fun q : Ω × Sample (Fin k × I) => T q.1 (i,s) (j,s)) :=
    (measurable_pi_apply (j,s)).comp ((measurable_pi_apply (i,s)).comp (hT.comp measurable_fst))
  simp only [deletionJointOutput_trace, ← deletionScalarQuadratic_eq_trace_probe, deletionScalarQuadratic,
    deletionRawQuadratic, deletionRowCoefficient, Matrix.transpose_apply, Matrix.partialTraceRight_apply,
    coordinate_apply]
  refine Finset.measurable_fun_sum _ fun a _ => ?_
  apply Measurable.mul ?_ (by fun_prop)
  exact (measurable_const.mul (Finset.measurable_fun_sum _ fun s _ => hEntry a.1.2 a.2.2 s)).div
    measurable_const

private theorem measurable_sub_matrix {M : Type*} (T R : Ω → Matrix M M ℂ)
    (hT : Measurable T) (hR : Measurable R) : Measurable (fun z => T z - R z) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)).sub
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR))

omit [DecidableEq I] in
private theorem measurable_gaussianScalarWeight (T R : Ω → Matrix (I × S) (I × S) ℂ)
    (hT : Measurable T) (hR : Measurable R) :
    Measurable (fun q : Ω × Sample (Fin k × I) => gaussianScalarWeight (T q.1) (R q.1) q.2) := by
  have hX : Measurable (fun z => T z - R z) := measurable_sub_matrix T R hT hR
  exact Complex.continuous_normSq.measurable.comp ((measurable_contact_trace _ hX).div
    ((Complex.continuous_ofReal.comp Complex.continuous_re).measurable.comp (measurable_contact_trace _ hT)))

/-- Average the conditional scalar estimate over the independently sampled
common exterior. This is the scalar factor prior to the Haar endpoint factors. -/
theorem integral_gaussianScalarWeight (hk : 2 < k) (T R : Ω → Matrix (I × S) (I × S) ℂ)
    (hT : Measurable T) (hR : Measurable R)
    (hPos : ∀ᵐ z ∂μ, (T z).PosSemidef) (hTr : ∀ᵐ z ∂μ, (T z).trace = 1)
    (hTrR : ∀ᵐ z ∂μ, (R z).trace = 1)
    (hMass : Integrable (fun z => gaussianScalarMass (T z) (R z)) μ) :
    let f := fun q : Ω × Sample (Fin k × I) => gaussianScalarWeight (T q.1) (R q.1) q.2
    Integrable f (μ.prod (law (Fin k × I))) ∧
      (∫ q, f q ∂(μ.prod (law (Fin k × I)))) ≤
        ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) *
          ∫ z, gaussianScalarMass (T z) (R z) ∂μ := by
  intro f
  let ν := law (Fin k × I)
  let C := ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2))
  have hf₀ (z : Ω) (g : Sample (Fin k × I)) : 0 ≤ f (z,g) := Complex.normSq_nonneg _
  have hMeas : AEStronglyMeasurable f (μ.prod ν) := (measurable_gaussianScalarWeight T R hT hR).aestronglyMeasurable
  have hSlice : ∀ᵐ z ∂μ, Integrable (fun g => f (z,g)) ν ∧
      (∫ g, f (z,g) ∂ν) ≤ C * gaussianScalarMass (T z) (R z) := by
    filter_upwards [hPos, hTr, hTrR] with z hp ht hr
    exact (deletion_scalar_joint_bound hk (T z) (R z) hp ht hr).2
  have hAvgNorm : Integrable (fun z => ∫ g, ‖f (z,g)‖ ∂ν) μ := by
    apply (hMass.const_mul C).mono' hMeas.norm.integral_prod_right'
    filter_upwards [hSlice] with z hz
    simp_rw [Real.norm_of_nonneg (hf₀ z _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hf₀ z))]
    exact hz.2
  have hInt : Integrable f (μ.prod ν) := (integrable_prod_iff hMeas).mpr ⟨hSlice.mono fun _ hz => hz.1, hAvgNorm⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod f hInt, ← integral_const_mul]
  exact integral_mono_ae hInt.integral_prod_left (hMass.const_mul C) (hSlice.mono fun _ hz => hz.2)

end Conditional

section Actual

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem gaussianBath_trace_eq_joint {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {a b : ℕ} (hk : 0 < a * b) (T : Matrix (I × S) (I × S) ℂ)
    (g : Sample (Fin (a * b) × I)) :
    (Matrix.tensorMapId (bathChannel (gaussianBathRows g)) T).trace = (deletionJointOutput T g).trace := by
  rw [trace_tensorMapId_eq_partialTrace,
    ← Matrix.mul_one (bathChannel (gaussianBathRows g) (Matrix.partialTraceRight T)),
    trace_gaussianBathRows_pairing hk]
  have hLift : FrontierHaar.bathLift a (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
    rw [FrontierHaar.bathLift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [hLift, Matrix.mul_one, ← Matrix.trace_partialTraceRight (deletionJointOutput T g)]
  dsimp only [deletionJointOutput, deletionJointOutputFromRows]
  rw [Matrix.partialTraceRight_real_smul, Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp)]
  rfl

private def numberedScalarRows (c : Cut G) (x : V) (hx : x ∉ c.removed) (p : ℕ) :
    Fin (p * D ^ (c.profile x).2 * D ^ (c.profile x).1) ≃
      (c.RootSelectedEdge x → Fin D) × ((c.RootTracedEdge x → Fin D) × Fin p) :=
  ((Equiv.prodComm (Fin (D ^ (c.profile x).1)) (Fin (p * D ^ (c.profile x).2))).trans
    finProdFinEquiv).symm.trans ((c.rootSelectedNumberingAt x hx D).prodCongr (c.rootBathNumberingAt x hx D p))

private theorem deletionJoint_trace_sub {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {k : ℕ} (T R : Matrix (I × S) (I × S) ℂ) (g : Sample (Fin k × I)) :
    (deletionJointOutput (T - R) g).trace = (deletionJointOutput T g).trace - (deletionJointOutput R g).trace := by
  have h := (Matrix.partialTraceRightLM (α := I) (β := S)).map_sub T R
  change Matrix.partialTraceRight (T - R) = Matrix.partialTraceRight T - Matrix.partialTraceRight R at h
  simp only [deletionJointOutput_trace, h, Matrix.transpose_sub, sub_mul, Matrix.trace_sub]

set_option maxHeartbeats 800000 in
/-- The actual graph scalar ratio is the joint Gaussian scalar ratio with
exactly the same root tensor in its numerator and its normalization. -/
theorem contactScalarWeight_eq_gaussian [NeZero D] [NeZero p] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) :
    let A := gaussianGraphRows z
    let g := c.numberedContactSample x hx (c.numberedScalarRows (D := D) x hx p) (z x)
    c.contactScalarWeight x hx z U U' =
      gaussianScalarWeight (c.contactInput x hx A U') (c.contactInput x hx A U) g := by
  classical
  intro A g
  let a := p * D ^ (c.profile x).2
  let b := D ^ (c.profile x).1
  let k := a * b
  let S := c.OtherSelectedEdge x → Fin D
  let s := (Real.sqrt p)⁻¹ * Real.sqrt k
  let e := (c.rootSelectedNumberingAt x hx D).prodCongr (Equiv.refl S)
  have hpNat : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr hpNat
  have hd : 0 < D := NeZero.pos D
  have hk : 0 < k := by dsimp only [k, a, b]; positivity
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs : ((s * s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show s * s ≠ 0 by unfold s; positivity)
  let J := fun W : Finset V => deletionJointOutput (c.contactInput x hx A W) g
  have hTrace (W : Finset V) : (c.contactLocalOutput x hx A W).trace = ((s * s : ℝ) : ℂ) * (J W).trace := by
    let X := c.contactLocalOutput x hx A W
    let Y := Matrix.tensorMapId (bathChannel (gaussianBathRows (a := a) (b := b) g)) (c.contactInput x hx A W)
    have hNum : X.submatrix e e = (s * s) • Y :=
      c.numberedRootOutput_eq_gaussian hk x hx (c.rootSelectedNumberingAt x hx D)
        (c.rootBathNumberingAt x hx D p) z (c.contactInput x hx A W)
    have hY : Y.trace = (J W).trace := gaussianBath_trace_eq_joint hk (c.contactInput x hx A W) g
    change X.trace = _
    rw [← Matrix.trace_submatrix_equiv e X, hNum, Matrix.trace_smul, hY, Complex.real_smul]
  have hT : (c.contactInput x hx A U').PosSemidef := ((c.fullDeletion x).selectedState_posSemidef A U').submatrix _
  have hNonneg : 0 ≤ (J U').trace := by
    unfold J
    rw [deletionJointOutput_trace]
    exact hT.partialTraceRight.transpose.trace_mul_nonneg (gaussianProbeMatrix_posSemidef g)
  have hReal : ((J U').trace.re : ℂ) = (J U').trace :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp hNonneg).2)
  unfold contactScalarWeight gaussianScalarWeight
  change Complex.normSq (((c.contactLocalOutput x hx A U').trace - (c.contactLocalOutput x hx A U).trace) /
    (c.contactLocalOutput x hx A U').trace) = _
  rw [hTrace U', hTrace U, deletionJoint_trace_sub]
  change _ = Complex.normSq (((J U').trace - (J U).trace) / ((J U').trace.re : ℂ))
  rw [hReal, ← mul_sub, mul_div_mul_left _ _ hs]

set_option maxHeartbeats 1800000 in
/-- The scalar contact estimate under the actual graph law, with the
exterior Hilbert–Schmidt mass kept explicit. -/
theorem integral_contactScalarWeight_le_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V)
    (hMass : Integrable (fun z : gaussianGraphSamples G D p =>
      gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
        (c.contactInput x hx (gaussianGraphRows z) U)) (gaussianGraphLaw G D p)) :
    let μ := gaussianGraphLaw G D p
    let k := p * D ^ (c.profile x).2 * D ^ (c.profile x).1
    Integrable (fun z => c.contactScalarWeight x hx z U U') μ ∧
      (∫ z, c.contactScalarWeight x hx z U U' ∂μ) ≤
        ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) *
          ∫ z, gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
            (c.contactInput x hx (gaussianGraphRows z) U) ∂μ := by
  classical
  intro μ k
  let _ : NeZero p := ⟨by omega⟩
  let Ω := gaussianGraphOutsideSamples G D p x
  let ν := gaussianGraphOutsideLaw G D p x
  let e := gaussianGraphSplit G D p x
  let I := c.FreshEdge x → Fin D
  let S := c.OtherSelectedEdge x → Fin D
  let T := fun z : Ω => c.contactInputOutside (p := p) x hx z U'
  let R := fun z : Ω => c.contactInputOutside (p := p) x hx z U
  let mass := fun z : Ω => gaussianScalarMass (T z) (R z)
  let outside := fun z : gaussianGraphSamples G D p => (e z).1
  let A := fun q : Ω × Sample (Fin k × I) => gaussianScalarWeight (T q.1) (R q.1) q.2
  let g := fun z : gaussianGraphSamples G D p =>
    ((e z).1, c.numberedContactSample x hx (c.numberedScalarRows (D := D) x hx p) (z x))
  let μroot := law (Fin k × I)
  have hT : Measurable T := c.measurable_contactInputOutside x hx U'
  have hR : Measurable R := c.measurable_contactInputOutside x hx U
  have hOut : MeasurePreserving outside μ ν :=
    (measurePreserving_fst (μ := ν) (ν := gaussianGraphSiteLaw G D p x)).comp (gaussianGraphSplit_measurePreserving x)
  have hg : MeasurePreserving g μ (ν.prod μroot) :=
    c.numberedContactSample_independent x hx (c.numberedScalarRows (D := D) x hx p)
  have hTr (W : Finset V) : ∀ᵐ z ∂ν, (c.contactInputOutside x hx z W).trace = 1 := by
    rw [← hOut.map_eq]
    have ht : Measurable (fun z : Ω => (c.contactInputOutside x hx z W).trace) :=
      continuous_id.matrix_trace.measurable.comp (c.measurable_contactInputOutside (D := D) (p := p) x hx W)
    apply (ae_map_iff hOut.aemeasurable (measurableSet_eq_fun ht measurable_const)).2
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with z hz
    change (c.contactInputOutside x hx (e z).1 W).trace = 1
    rw [c.contactInputOutside_split x hx z W, contactInput, Matrix.trace_submatrix_equiv]
    exact (c.fullDeletion x).selectedState_trace _ _ (hz (c.fullDeletion x) W)
  have hPos : ∀ᵐ z ∂ν, (T z).PosSemidef := ae_of_all _ fun z =>
    ((c.fullDeletion x).selectedState_posSemidef _ _).submatrix _
  have hMeas : Measurable mass := by
    have hEval (i j : I) (s : S) : Measurable (fun z => (T z - R z) (i,s) (j,s)) :=
      (measurable_pi_apply (j,s)).comp ((measurable_pi_apply (i,s)).comp (measurable_sub_matrix T R hT hR))
    simp only [mass, gaussianScalarMass, Matrix.partialTraceRight_apply]
    exact Finset.measurable_fun_sum _ fun j _ => Complex.continuous_normSq.measurable.comp
      (Finset.measurable_fun_sum _ fun s _ => hEval j.1 j.2 s)
  have hMassEq (z : gaussianGraphSamples G D p) : mass (outside z) =
      gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
        (c.contactInput x hx (gaussianGraphRows z) U) := by
    unfold mass T R outside
    rw [c.contactInputOutside_split x hx z U', c.contactInputOutside_split x hx z U]
  have hMassOutside : Integrable mass ν := (hOut.integrable_comp hMeas.aestronglyMeasurable).1
    (hMass.congr (ae_of_all _ fun z => (hMassEq z).symm))
  have hk : 2 < k := by
    have hd : 0 < D := NeZero.pos D
    have ha : p ≤ p * D ^ (c.profile x).2 := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : D ≤ D ^ (c.profile x).1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hd (Nat.succ_le_of_lt ho)
    exact (by decide : 2 < 2 * 2).trans_le (Nat.mul_le_mul ((Nat.succ_le_of_lt hp).trans ha) (hD.trans hb))
  obtain ⟨hInt, hBound⟩ := integral_gaussianScalarWeight hk T R hT hR hPos (hTr U') (hTr U) hMassOutside
  have hEq (z : gaussianGraphSamples G D p) : c.contactScalarWeight x hx z U U' = A (g z) := by
    rw [c.contactScalarWeight_eq_gaussian x hx z U U']
    simp only [A, g, T, R]
    rw [c.contactInputOutside_split x hx z U', c.contactInputOutside_split x hx z U]
  have hIntA : Integrable A (ν.prod μroot) := hInt
  refine ⟨(hg.integrable_comp_of_integrable hIntA).congr (ae_of_all _ fun z => (hEq z).symm), ?_⟩
  have hLeft : (∫ z, c.contactScalarWeight x hx z U U' ∂μ) = ∫ q, A q ∂(ν.prod μroot) := by
    simp_rw [hEq]
    have hm := integral_map hg.aemeasurable (hg.map_eq.symm ▸ hIntA.aestronglyMeasurable)
    exact (hg.map_eq ▸ hm).symm
  have hRight : (∫ z, mass z ∂ν) = ∫ z, gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
      (c.contactInput x hx (gaussianGraphRows z) U) ∂μ := by
    have hm := integral_map hOut.aemeasurable (hOut.map_eq.symm ▸ hMassOutside.aestronglyMeasurable)
    exact (hOut.map_eq ▸ hm).trans (integral_congr_ae (ae_of_all _ hMassEq))
  rw [hLeft, ← hRight]
  exact hBound

theorem integral_contactScalarWeight_le (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (ho : 0 < (c.profile x).1) (U U' : Finset V)
    (hMass : Integrable (fun z : gaussianGraphSamples G 5 p =>
      gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
        (c.contactInput x hx (gaussianGraphRows z) U)) (gaussianGraphLaw G 5 p)) :
    let μ := gaussianGraphLaw G 5 p
    let k := p * 5 ^ (c.profile x).2 * 5 ^ (c.profile x).1
    Integrable (fun z => c.contactScalarWeight x hx z U U') μ ∧
      (∫ z, c.contactScalarWeight x hx z U U' ∂μ) ≤
        ((k : ℝ) + 2) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) *
          ∫ z, gaussianScalarMass (c.contactInput x hx (gaussianGraphRows z) U')
            (c.contactInput x hx (gaussianGraphRows z) U) ∂μ :=
  c.integral_contactScalarWeight_le_at (D := 5) (by decide) x hx hp ho U U' hMass

end Actual

end

end PEPSProofs.FrontierFive.Cut
