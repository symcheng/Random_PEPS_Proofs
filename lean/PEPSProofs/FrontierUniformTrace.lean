import PEPSProofs.FrontierExteriorCoordinates
import PEPSProofs.FrontierExteriorFull
import PEPSProofs.FixedObservableUniform

/-! Mean trace distance of the actual exterior from its projected sector moments. -/

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

open FrontierMatrixSectors

noncomputable section

private theorem omission_weight_sum (q : ℝ) (n : ℕ) :
    (∑ choose : Fin n → Bool, q ^ omittedCount choose) = (1 + q) ^ n := by
  have hprod (choose : Fin n → Bool) :
      q ^ omittedCount choose = ∏ i, (if choose i = false then q else 1) := by
    rw [omittedCount, ← Finset.prod_const, Finset.prod_filter]
  simp_rw [hprod]
  have hsum : (∏ _i : Fin n, ∑ b : Bool, if b = false then q else 1) =
      (∑ choose : Fin n → Bool, ∏ i, if choose i = false then q else 1) := by
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← hsum]
  simp [add_comm]

/-- Each projected sector contributes its exact omitted-leg weight `D⁻¹`. -/
theorem uniform_second_frobenius_of_sectors {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D n : ℕ} [NeZero D] (Δ : Ω → Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ)
    {M : ℝ}
    (hint : ∀ choose : Fin n → Bool,
      Integrable (fun x ↦ projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose) μ)
    (hbound : ∀ choose : Fin n → Bool,
      (∫ x, projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose ∂μ) ≤ M) :
    Integrable (fun x ↦ ‖Δ x‖ ^ 2) μ ∧ (∫ x, ‖Δ x‖ ^ 2 ∂μ) ≤ (1 + 1 / (D : ℝ)) ^ n * M := by
  let a := fun choose : Fin n → Bool ↦ (1 / (D : ℝ)) ^ omittedCount choose
  let err := fun (choose : Fin n → Bool) x ↦ projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose
  have hsum (x : Ω) : (∑ choose, a choose * err choose x) = ‖Δ x‖ ^ 2 := by
    simpa only [a, err, sectorSquared_eq_projMarginal, exteriorRegisterMatrix, Matrix.frobenius_norm_submatrix_equiv] using
      sum_sectorSquared_eq n (exteriorRegisterMatrix n (Δ x))
  have hw (choose : Fin n → Bool) : Integrable (fun x ↦ a choose * err choose x) μ := (hint choose).const_mul _
  refine ⟨(integrable_finsetSum _ fun choose _ ↦ hw choose).congr (ae_of_all _ hsum), ?_⟩
  rw [integral_congr_ae (ae_of_all _ fun x ↦ (hsum x).symm), integral_finsetSum _ fun choose _ ↦ hw choose]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ choose, a choose * M := Finset.sum_le_sum fun choose _ ↦
      mul_le_mul_of_nonneg_left (hbound choose) (by dsimp [a]; positivity)
    _ = _ := by rw [← Finset.sum_mul, omission_weight_sum]

theorem uniform_mean_trace_of_sectors {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D n : ℕ} [NeZero D] (Δ : Ω → Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ)
    (hΔ : AEStronglyMeasurable Δ μ) {M : ℝ}
    (hint : ∀ choose : Fin n → Bool,
      Integrable (fun x ↦ projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose) μ)
    (hbound : ∀ choose : Fin n → Bool,
      (∫ x, projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose ∂μ) ≤ M) :
    (∫ x, Matrix.traceNorm (Δ x) ∂μ) ≤ Real.sqrt ((D + 1 : ℝ) ^ n) * Real.sqrt M := by
  obtain ⟨hsecond, hsq⟩ := uniform_second_frobenius_of_sectors μ Δ hint hbound
  refine (integral_traceNorm_le_sqrt_second_moment μ Δ hΔ hsecond).2.trans ?_
  calc
    _ ≤ Real.sqrt ((D ^ n : ℕ) : ℝ) * Real.sqrt ((1 + 1 / (D : ℝ)) ^ n * M) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = _ := by
      have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
      rw [Nat.cast_pow, Real.sqrt_mul (by positivity : 0 ≤ (1 + 1 / (D : ℝ)) ^ n), ← mul_assoc,
        ← Real.sqrt_mul (by positivity : 0 ≤ (D : ℝ) ^ n), ← mul_pow,
        show (D : ℝ) * (1 + 1 / (D : ℝ)) = D + 1 by field_simp]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

private def exteriorLabels (X : Finset V) : ((exteriorCut G X).SelectedEdge → Fin D) ≃
    ((exteriorCut G X).BoundaryEdge → Fin D) :=
  (Equiv.subtypeUnivEquiv (exteriorCut_isSelected X)).arrowCongr (Equiv.refl _)

private theorem selectedState_exterior (X : Finset V) (A : SiteRows G D p) (U : Finset V) :
    let c := exteriorCut G X
    c.selectedState A U = (c.cutState A U).submatrix (exteriorLabels X) (exteriorLabels X) := by
  intro c
  let _ : IsEmpty c.TracedEdge := ⟨fun e ↦ e.property (exteriorCut_isSelected X e.val)⟩
  classical
  ext i j
  simp only [Cut.selectedState, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    Finset.univ_unique, Finset.sum_singleton]
  have he (s : c.SelectedEdge → Fin D) (t : c.TracedEdge → Fin D) :
      c.splitBoundary.symm (s, t) = exteriorLabels X s := by
    funext e
    simp [Cut.splitBoundary, Equiv.piEquivPiSubtypeProd, exteriorLabels, c, exteriorCut_isSelected]
  exact congrArg₂ (fun s t ↦ c.cutState A U s t) (he i _) (he j _)

private theorem numberedExteriorState_cutState {n : ℕ} (X : Finset V)
    (order : Fin n ≃ (exteriorCut G X).selected) (A : SiteRows G D p) (U : Finset V) :
    let c := exteriorCut G X
    let e := (c.numberedExteriorIndex (D := D) order).trans (exteriorLabels X)
    c.numberedExteriorState order A U = (c.cutState A U).submatrix e e := by
  simp only [Cut.numberedExteriorState, selectedState_exterior, Matrix.submatrix_submatrix, Equiv.coe_trans]

set_option maxHeartbeats 900000 in
private theorem exterior_traceNorm_eq {n : ℕ} (X : Finset V) (order : Fin n ≃ (exteriorCut G X).selected)
    (U U' : Finset V) (x : gaussianGraphSamples G D p) :
    let c := exteriorCut G X
    c.gaussianCutStateDistance U U' x = Matrix.traceNorm (c.numberedExteriorState order (gaussianGraphRows x) U' -
      c.numberedExteriorState order (gaussianGraphRows x) U) := by
  intro c
  let A := gaussianGraphRows x
  let e := (c.numberedExteriorIndex (D := D) order).trans (exteriorLabels X)
  let M := c.cutState A U' - c.cutState A U
  have he (S : Finset V) : c.numberedExteriorState order A S = (c.cutState A S).submatrix e e :=
    numberedExteriorState_cutState X order A S
  simp only [show c.numberedExteriorState order (gaussianGraphRows x) U' = _ from he U',
    show c.numberedExteriorState order (gaussianGraphRows x) U = _ from he U,
    ← Matrix.rectangularTraceNorm_square, Cut.gaussianCutStateDistance]
  have hneg : c.cutState A U - c.cutState A U' = -M := (neg_sub _ _).symm
  rw [hneg]
  change Matrix.rectangularTraceNorm (-M) = Matrix.rectangularTraceNorm (Matrix.reindex e.symm e.symm M)
  rw [Matrix.rectangularTraceNorm_reindex, ← neg_one_smul ℂ M, Matrix.rectangularTraceNorm_smul,
    norm_neg, norm_one, one_mul]

set_option maxHeartbeats 800000 in
private theorem measurable_numberedExteriorState {n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (U : Finset V) :
    Measurable (fun x : gaussianGraphSamples G D p ↦ c.numberedExteriorState order (gaussianGraphRows x) U) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  let e := c.numberedExteriorIndex (D := D) order
  exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp
    (c.measurable_gaussianSelectedState (D := D) (p := p) U))

private theorem numberedExteriorDifference_measurable {n : ℕ} (c : Cut G) (order : Fin n ≃ c.selected)
    (U U' : Finset V) : AEStronglyMeasurable (fun x : gaussianGraphSamples G D p ↦
      c.numberedExteriorState order (gaussianGraphRows x) U' - c.numberedExteriorState order (gaussianGraphRows x) U)
      (gaussianGraphLaw G D p) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (D ^ n) → Fin (D ^ n) → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin (D ^ n)) (Fin (D ^ n)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (D ^ n) → Fin (D ^ n) → ℂ))
  exact ((measurable_numberedExteriorState c order U').sub
    (measurable_numberedExteriorState c order U)).aestronglyMeasurable

private theorem numberedExterior_sector_bound {n : ℕ} [NeZero D] (hp : 1 < p)
    (X U U' : Finset V) (w : V) (t : ℕ) (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (order : Fin n ≃ (exteriorCut G X).selected) {M : ℝ}
    (hbound : ∀ c : Cut G, c.Far w t → c.gaussianErrorMean (D := D) (p := p) U U' ≤ M) :
    let c := exteriorCut G X
    let Δ := fun x : gaussianGraphSamples G D p ↦
      c.numberedExteriorState order (gaussianGraphRows x) U' - c.numberedExteriorState order (gaussianGraphRows x) U
    ∀ choose : Fin n → Bool,
      Integrable (fun x ↦ projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose) (gaussianGraphLaw G D p) ∧
      (∫ x, projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose ∂gaussianGraphLaw G D p) ≤ M := by
  intro c Δ choose
  have hEq (x : gaussianGraphSamples G D p) :
      projectedMarginalSquared n Unit (exteriorRegisterMatrix n (Δ x)) choose =
        (c.maskCut order choose).observedErrorAt (gaussianGraphRows x) U U' :=
    (c.mask_observedErrorAt_eq_uniform_sector order choose _ U U').symm
  refine ⟨((c.maskCut order choose).integrable_gaussianErrorAt hp U U').congr
    (ae_of_all _ fun x ↦ (hEq x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hEq)]
  exact hbound (c.maskCut order choose) (c.maskCut_far order choose w t (exteriorCut_far X w t hfar))

/-- Any uniform decay bound for the actual cut-indexed sector means gives
trace-norm decay on a fixed exterior support. -/
theorem gaussian_exterior_trace_of_projected [NeZero D] (hp : 1 < p) (hdegree : ∀ v, G.degree v = 4)
    (X U U' : Finset V) (w : V) {m : ℕ} (hm : X.card ≤ m) (t : ℕ)
    (hfar : ∀ x ∈ X, t + 1 ≤ G.dist w x) {M : ℝ}
    (hbound : ∀ c : Cut G, c.Far w t → c.gaussianErrorMean (D := D) (p := p) U U' ≤ M) :
    (∫ x, (exteriorCut G X).gaussianCutStateDistance U U' x ∂gaussianGraphLaw G D p) ≤
      (D + 1 : ℝ) ^ (2 * m) * Real.sqrt M := by
  let c := exteriorCut G X
  let n := c.selected.card
  let order : Fin n ≃ c.selected := (finCongr (Fintype.card_coe c.selected).symm).trans (Fintype.equivFin c.selected).symm
  let μ := gaussianGraphLaw G D p
  let Δ := fun x : gaussianGraphSamples G D p ↦
    c.numberedExteriorState order (gaussianGraphRows x) U' - c.numberedExteriorState order (gaussianGraphRows x) U
  have hΔ : AEStronglyMeasurable Δ μ := numberedExteriorDifference_measurable c order U U'
  have hspec := numberedExterior_sector_bound hp X U U' w t hfar order hbound
  have hn : n ≤ 4 * m := (exteriorCut_card_le hdegree X).trans (Nat.mul_le_mul_left 4 hm)
  rw [integral_congr_ae (ae_of_all _ (exterior_traceNorm_eq X order U U'))]
  refine (uniform_mean_trace_of_sectors μ Δ hΔ (fun i ↦ (hspec i).1) (fun i ↦ (hspec i).2)).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    _ ≤ Real.sqrt ((D + 1 : ℝ) ^ (4 * m)) := by
      apply Real.sqrt_le_sqrt (pow_le_pow_right₀ ?_ hn)
      linarith [Nat.cast_nonneg (α := ℝ) D]
    _ = _ := by
      rw [show 4 * m = (2 * m) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]

/-- Uniform sector decay supplies the exterior hypothesis of the observable algorithm. -/
theorem fixedExteriorDecay_of_gaussianSectorDecay [NeZero D] (hp : 1 < p)
    (hdegree : ∀ v, G.degree v = 4) (m : ℕ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hsector : ∀ (U : Finset V) (w : V) (t : ℕ) (c : Cut G), w ∉ U → c.Far w t →
      c.gaussianErrorMean (D := D) (p := p) U (insert w U) ≤ C * ρ ^ t) :
    FixedExteriorDecay G D p m ((D + 1 : ℝ) ^ (2 * m) * Real.sqrt C) (-Real.log ρ / 2) := by
  intro X U w hX _ hwU _ t hfar
  refine (gaussian_exterior_trace_of_projected hp hdegree X U (insert w U) w hX t hfar
    (fun c hc ↦ hsector U w t c hwU hc)).trans_eq ?_
  rw [Real.sqrt_mul hC, ← mul_assoc, Real.sqrt_eq_rpow (ρ ^ t), ← Real.rpow_natCast_mul hρ.le,
    Real.rpow_def_of_pos hρ]
  congr 2
  ring

/-- The ordinary Frobenius distance for the same two Gaussian cavities. -/
def gaussianCavityFrobenius (U U' : Finset V) (v : V) (x : gaussianGraphSamples G D p) : ℝ :=
  ‖gaussianGraphCavityState (gaussianGraphRows x) U' v - gaussianGraphCavityState (gaussianGraphRows x) U v‖

/-- A singleton exterior has at most four virtual legs. Its mean Frobenius
distance retains a dimension-independent prefactor from the sector bounds. -/
theorem gaussianCavityFrobenius_of_projected [NeZero D] (hp : 1 < p) (hdegree : ∀ v, G.degree v = 4)
    (U U' : Finset V) (v w : V) (t : ℕ) (hfar : t + 1 ≤ G.dist w v)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ c : Cut G, c.Far w t → c.gaussianErrorMean (D := D) (p := p) U U' ≤ M) :
    Integrable (gaussianCavityFrobenius U U' v) (gaussianGraphLaw G D p) ∧
      (∫ x, gaussianCavityFrobenius U U' v x ∂gaussianGraphLaw G D p) ≤ 4 * Real.sqrt M := by
  let c := exteriorCut G {v}
  let n := c.selected.card
  let order : Fin n ≃ c.selected := (finCongr (Fintype.card_coe c.selected).symm).trans (Fintype.equivFin c.selected).symm
  let μ := gaussianGraphLaw G D p
  let Δ := fun x : gaussianGraphSamples G D p ↦
    c.numberedExteriorState order (gaussianGraphRows x) U' - c.numberedExteriorState order (gaussianGraphRows x) U
  have hΔ : AEStronglyMeasurable Δ μ := numberedExteriorDifference_measurable c order U U'
  have hspec := numberedExterior_sector_bound hp {v} U U' w t
    (fun x hx ↦ (Finset.mem_singleton.mp hx).symm ▸ hfar) order hbound
  obtain ⟨hint, hsq⟩ := uniform_second_frobenius_of_sectors μ Δ
    (fun i ↦ (hspec i).1) (fun i ↦ (hspec i).2)
  obtain ⟨hi, hmean⟩ := integral_norm_le_sqrt_second_moment μ Δ hΔ hint
  have hEq (x : gaussianGraphSamples G D p) : ‖Δ x‖ = gaussianCavityFrobenius U U' v x := by
    let A := gaussianGraphRows x
    let e := (c.numberedExteriorIndex (D := D) order).trans (exteriorLabels {v})
    let f := (Fintype.equivFin (SiteIndex G D v)).symm.trans (c.oneHoleIndexEquiv (D := D) v rfl)
    let nearest := c.cutState A U' - c.cutState A U
    have he (T : Finset V) : c.numberedExteriorState order A T = (c.cutState A T).submatrix e e :=
      numberedExteriorState_cutState {v} order A T
    have hf (T : Finset V) : gaussianGraphCavityState A T v = (c.cutState A T).submatrix f f := by
      unfold gaussianGraphCavityState
      rw [← c.cutState_oneHole v rfl A T, Matrix.submatrix_submatrix]
      rfl
    change ‖c.numberedExteriorState order A U' - c.numberedExteriorState order A U‖ =
      ‖gaussianGraphCavityState A U' v - gaussianGraphCavityState A U v‖
    rw [he U', he U, hf U', hf U]
    change ‖nearest.submatrix e e‖ = ‖nearest.submatrix f f‖
    rw [Matrix.frobenius_norm_submatrix_equiv, Matrix.frobenius_norm_submatrix_equiv]
  have hn : n ≤ 4 := by simpa only [Finset.card_singleton, mul_one] using exteriorCut_card_le hdegree {v}
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h2 : (1 + 1 / (D : ℝ)) ≤ 2 := by
    have h := (div_le_one (zero_lt_one.trans_le hD)).mpr hD
    linarith
  have hP : (1 + 1 / (D : ℝ)) ^ n ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hn
      _ = _ := by norm_num
  refine ⟨hi.congr (ae_of_all _ hEq), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ hEq)]
  refine hmean.trans ((Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_right hP hM))).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Parseval on the actual single-hole cut, before taking expectations.
Allows the exterior rows to depend on a prescribed Born history. -/
theorem oneHole_frobenius_sq_eq_mask_sum [NeZero D] (v : V) {n : ℕ}
    (order : Fin n ≃ (exteriorCut G {v}).selected)
    (A : SiteRows G D p) (U U' : Finset V) :
    ‖cavityState (activityOperators A U') v - cavityState (activityOperators A U) v‖ ^ 2 =
      ∑ choose : Fin n → Bool, (1 / (D : ℝ)) ^ omittedCount choose *
        ((exteriorCut G {v}).maskCut order choose).observedErrorAt A U U' := by
  let c := exteriorCut G {v}
  let e := (c.numberedExteriorIndex (D := D) order).trans (exteriorLabels {v})
  let f := c.oneHoleIndexEquiv (D := D) v rfl
  let X := c.cutState A U' - c.cutState A U
  let Y := c.numberedExteriorState order A U' - c.numberedExteriorState order A U
  have he : Y = X.submatrix e e := by
    unfold Y X
    rw [numberedExteriorState_cutState, numberedExteriorState_cutState]
    rfl
  have hsum : (∑ choose : Fin n → Bool, (1 / (D : ℝ)) ^ omittedCount choose *
      (c.maskCut order choose).observedErrorAt A U U') = ‖Y‖ ^ 2 := by
    simp_rw [Cut.mask_observedErrorAt_eq_uniform_sector]
    simpa only [Y, sectorSquared_eq_projMarginal, exteriorRegisterMatrix,
      Matrix.frobenius_norm_submatrix_equiv] using sum_sectorSquared_eq n (exteriorRegisterMatrix n Y)
  rw [hsum, he, ← c.cutState_oneHole v rfl A U', ← c.cutState_oneHole v rfl A U]
  change ‖X.submatrix f f‖ ^ 2 = _
  rw [Matrix.frobenius_norm_submatrix_equiv, Matrix.frobenius_norm_submatrix_equiv]

end

end PEPSProofs.FrontierFive
