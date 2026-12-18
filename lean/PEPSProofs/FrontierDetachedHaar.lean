import PEPSProofs.FrontierHaarBoundary
import PEPSProofs.FrontierRootNumbering
import PEPSProofs.UniformFrontierCertificate
import PEPSProofs.FrontierDetachedEnergy
import PEPSProofs.FreshSiteIntegral

/-! A detached root has a single fresh-input configuration. Its normalized
output is the bath marginal of a rank-one Gaussian density. -/

namespace PEPSProofs.FrontierHaar

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

/-- The untraced rank-one Gaussian output normalized by its trace. -/
def detachedAugmentedDensity (g : Sample (Fin 1 × Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  (gaussianProbeMatrix g).trace⁻¹ • gaussianProbeMatrix g

private theorem detachedAugmentedDensity_posSemidef (g : Sample (Fin 1 × Fin n)) :
    (detachedAugmentedDensity g).PosSemidef :=
  (gaussianProbeMatrix_posSemidef g).smul
    (inv_nonneg.mpr (gaussianProbeMatrix_posSemidef g).trace_nonneg)

private theorem detachedAugmentedDensity_trace_ae (hn : 1 < n) :
    ∀ᵐ g ∂law (Fin 1 × Fin n), (detachedAugmentedDensity g).trace = 1 := by
  let τ : Matrix (Fin n) (Fin n) ℂ := (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hτ : τ.PosSemidef := Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have htr : τ.trace = 1 := by
    simp [τ, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, hn']
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 1) τ hτ htr] with g hg
  have hg' : (gaussianProbeMatrix g).trace ≠ 0 := by
    intro h0
    simp [gaussianProbeTrace, τ, Matrix.trace_smul, h0] at hg
  simp [detachedAugmentedDensity, Matrix.trace_smul, hg']

private theorem detachedAugmentedDensity_rotate (U : unitaryGroup (Fin n) ℂ) (g : Sample (Fin 1 × Fin n)) :
    detachedAugmentedDensity (gaussianRotateRows 1 U g) =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * detachedAugmentedDensity g * (U : Matrix (Fin n) (Fin n) ℂ) := by
  let V : Matrix (Fin n) (Fin n) ℂ := U
  have ht : (Vᴴ * gaussianProbeMatrix g * V).trace = (gaussianProbeMatrix g).trace := by
    rw [Matrix.trace_mul_cycle, show V * Vᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mul]
  rw [detachedAugmentedDensity, gaussianProbeMatrix_rotate]
  change (Vᴴ * gaussianProbeMatrix g * V).trace⁻¹ • (Vᴴ * gaussianProbeMatrix g * V) = _
  rw [ht]
  simp only [detachedAugmentedDensity, Matrix.mul_smul, Matrix.smul_mul, V]

@[fun_prop] private theorem measurable_detachedAugmentedDensity :
    Measurable (detachedAugmentedDensity (n := n)) := by
  have hGram (i j : Fin n) : Measurable (fun x : Sample (Fin 1 × Fin n) => gaussianProbeMatrix x i j) := by
    simp only [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [detachedAugmentedDensity, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  exact (Finset.measurable_fun_sum _ fun k _ => hGram k k).inv.mul (hGram i j)

variable {D : ℕ}

/-- Raw summed traceless-basis energy on the Gaussian root. -/
def detachedAugmentedEnergy (e : Endpoint D) (g : Sample (Fin 1 × Fin e.Dim)) : ℝ :=
  ∑ j, ‖(detachedAugmentedDensity g * bathLift e.bath (e.observable j)).trace‖ ^ 2

private def detachedHaarEnergy (e : Endpoint D)
    (z : Sample (Fin 1 × Fin e.Dim) × unitaryGroup (Fin e.Dim) ℂ) : ℝ :=
  ∑ j, ‖(detachedAugmentedDensity z.1 * e.rotated j z.2).trace‖ ^ 2

private theorem detachedHaarEnergy_eq_rotated (e : Endpoint D)
    (g : Sample (Fin 1 × Fin e.Dim)) (U : unitaryGroup (Fin e.Dim) ℂ) :
    detachedHaarEnergy e (g, U) = detachedAugmentedEnergy e (gaussianRotateRows 1 U g) := by
  unfold detachedHaarEnergy detachedAugmentedEnergy
  simp only [detachedAugmentedDensity_rotate]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (detachedAugmentedDensity g * e.rotated j U).trace =
      (((U : Matrix _ _ ℂ)ᴴ * detachedAugmentedDensity g * (U : Matrix _ _ ℂ)) *
        bathLift e.bath (e.observable j)).trace := by
    rw [Endpoint.rotated, Matrix.star_eq_conjTranspose]
    let A := detachedAugmentedDensity g
    let V : Matrix (Fin e.Dim) (Fin e.Dim) ℂ := U
    let B := bathLift e.bath (e.observable j)
    calc
      _ = ((A * V * B) * Vᴴ).trace := by simp only [A, V, B, mul_assoc]
      _ = (Vᴴ * (A * V * B)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [A, V, B, mul_assoc]
  rw [h]

private theorem measurable_detachedHaarEnergy (e : Endpoint D) : Measurable (detachedHaarEnergy e) := by
  have hA (i j : Fin e.Dim) : Measurable
      (fun z : Sample (Fin 1 × Fin e.Dim) × unitaryGroup (Fin e.Dim) ℂ =>
        detachedAugmentedDensity z.1 i j) :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_detachedAugmentedDensity)).comp
      measurable_fst
  have hU (k : Fin ((D ^ 2 - 1) ^ e.selected)) (i j : Fin e.Dim) : Measurable
      (fun z : Sample (Fin 1 × Fin e.Dim) × unitaryGroup (Fin e.Dim) ℂ =>
        e.rotated k z.2 i j) := by
    have hRot : Continuous (e.rotated k) :=
      (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
    exact (((continuous_apply j).comp ((continuous_apply i).comp hRot)).comp continuous_snd).measurable
  unfold detachedHaarEnergy
  apply Finset.measurable_fun_sum
  intro k _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => (hA i j).mul (hU k j i)).norm.pow_const 2

set_option maxHeartbeats 800000 in
/-- The unrotated Gaussian root pays at most the exact single-output Haar
factor. Its global law is invariant under the rotations used in the average. -/
theorem integral_detachedAugmentedEnergy_le (e : Endpoint D) :
    Integrable (detachedAugmentedEnergy e) (law (Fin 1 × Fin e.Dim)) ∧
      (∫ g, detachedAugmentedEnergy e g ∂law (Fin 1 × Fin e.Dim)) ≤ e.factor := by
  let μ := law (Fin 1 × Fin e.Dim)
  let ν := unitaryHaar (Fin e.Dim)
  let f := detachedAugmentedEnergy e
  let J := detachedHaarEnergy e
  have hBounds : ∀ᵐ g ∂μ, Integrable (fun U => J (g, U)) ν ∧
      (∫ U, J (g, U) ∂ν) ≤ e.factor := by
    filter_upwards [detachedAugmentedDensity_trace_ae e.dim_gt_one] with g hg
    have hA := detachedAugmentedDensity_posSemidef g
    have hN := frobenius_sq_le_one_of_density _ hA hg
    have hInt : Integrable (fun U => J (g, U)) ν :=
      integrable_finsetSum _ fun j _ => integrable_haar_squared_readout
        (detachedAugmentedDensity g) (bathLift e.bath (e.observable j))
    have hE := haar_spectator_coordinate_sum e.dim_gt_one (detachedAugmentedDensity g)
        e.observable e.hermitian e.traceless e.normalized
    refine ⟨hInt, ?_⟩
    change (∫ U, detachedHaarEnergy e (g, U) ∂ν) ≤ _
    rw [show (∫ U, detachedHaarEnergy e (g, U) ∂ν) =
        e.factor * (‖detachedAugmentedDensity g‖ ^ 2 -
          ‖(detachedAugmentedDensity g).trace‖ ^ 2 / (e.Dim : ℝ)) from by
            simpa only [detachedHaarEnergy, Endpoint.rotated, Endpoint.factor, Fintype.card_fin, Nat.cast_pow] using hE]
    exact mul_le_of_le_one_right e.factor_nonneg ((sub_le_self _ (by positivity)).trans hN)
  obtain ⟨hJ, hJBound⟩ := integral_fresh_site_bound μ ν (measurable_detachedHaarEnergy e).aestronglyMeasurable
    (fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrable_const e.factor) hBounds
  have hLeft : ∀ᵐ U ∂ν, Integrable (fun g => J (g, U)) μ := hJ.prod_left_ae
  obtain ⟨U, hU⟩ := hLeft.exists
  have hRot (U : unitaryGroup (Fin e.Dim) ℂ) :=
    gaussianRotateRows_measurePreserving 1 U
  have hF : Integrable f μ := by
    apply ((hRot U).integrable_comp_emb (gaussianRotateRows 1 U).toMeasurableEquiv.measurableEmbedding).mp
    simpa only [Function.comp_def, ← detachedHaarEnergy_eq_rotated, J, f] using hU
  have hEq (U : unitaryGroup (Fin e.Dim) ℂ) :
      (∫ g, J (g, U) ∂μ) = ∫ g, f g ∂μ := by
    simp only [J, detachedHaarEnergy_eq_rotated]
    let eU := (gaussianRotateRows 1 U).toMeasurableEquiv
    have hMeasure : MeasurePreserving eU μ μ := hRot U
    exact hMeasure.integral_comp' f
  refine ⟨hF, ?_⟩
  calc
    _ = ∫ U, ∫ g, J (g, U) ∂μ ∂ν := by
      simp only [hEq, integral_const, probReal_univ, one_smul]
      rfl
    _ = ∫ z, J z ∂μ.prod ν := (integral_prod_symm J hJ).symm
    _ ≤ _ := by simpa only [integral_const, probReal_univ, one_smul] using hJBound

/-- The singleton input column, with the selected indices and bath indices
read out in the order used by the local bath channel. -/
def detachedGaussianRows (a b : ℕ) (g : Sample (Fin 1 × Fin (a * b))) :
    Matrix (Fin b × Fin a) (Fin 1) ℂ :=
  Matrix.of fun j i => coordinate (i, finProdFinEquiv (j.2, j.1)) g

private theorem bathChannel_detachedGaussianRows (a b : ℕ)
    (g : Sample (Fin 1 × Fin (a * b))) (k : ℂ) :
    FrontierFive.Cut.bathChannel (k • detachedGaussianRows a b g) 1 =
      (k * star k) • Matrix.partialTraceLeft
        ((gaussianProbeMatrix g).submatrix finProdFinEquiv finProdFinEquiv) := by
  ext i j
  simp only [FrontierFive.Cut.bathChannel_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Fin.sum_univ_one, mul_one, detachedGaussianRows, Matrix.of_apply, map_mul,
    Matrix.partialTraceLeft_apply, Matrix.submatrix_apply, gaussianProbeMatrix_apply,
    gaussianSiteEntry, Nat.cast_one, inv_one, one_mul, ← Complex.star_def]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem normalize_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (k : ℂ) (hk : k ≠ 0) :
    (k • A).trace⁻¹ • (k • A) = A.trace⁻¹ • A := by
  rw [Matrix.trace_smul, smul_eq_mul, smul_smul]
  congr 1
  by_cases h : A.trace = 0
  · simp [h]
  · field_simp

/-- The output of the singleton-input bath channel with trace normalization. -/
def detachedGaussianOutput (a b : ℕ) (g : Sample (Fin 1 × Fin (a * b))) (k : ℂ) :
    Matrix (Fin b) (Fin b) ℂ :=
  let R := FrontierFive.Cut.bathChannel (k • detachedGaussianRows a b g) 1
  R.trace⁻¹ • R

/-- The nonzero scalar on the site's Gaussian rows cancels exactly. -/
theorem detachedGaussianOutput_eq_partialTrace (a b : ℕ)
    (g : Sample (Fin 1 × Fin (a * b))) {k : ℂ} (hk : k ≠ 0) :
    detachedGaussianOutput a b g k =
      Matrix.partialTraceLeft ((detachedAugmentedDensity g).submatrix finProdFinEquiv finProdFinEquiv) := by
  rw [detachedGaussianOutput, bathChannel_detachedGaussianRows, normalize_smul _ _ (mul_ne_zero hk (star_ne_zero.mpr hk)),
    Matrix.trace_partialTraceLeft, Matrix.trace_submatrix_equiv]
  ext i j
  simp only [detachedAugmentedDensity, Matrix.smul_apply, Matrix.partialTraceLeft_apply,
    Matrix.submatrix_apply, smul_eq_mul, Finset.mul_sum]

theorem detachedGaussianOutput_trace_readout (a b : ℕ)
    (g : Sample (Fin 1 × Fin (a * b))) {k : ℂ} (hk : k ≠ 0) (B : Matrix (Fin b) (Fin b) ℂ) :
    (detachedGaussianOutput a b g k * B).trace =
      (detachedAugmentedDensity g * bathLift a B).trace := by
  rw [detachedGaussianOutput_eq_partialTrace a b g hk,
    Matrix.trace_partialTraceLeft_mul, ← Matrix.trace_submatrix_equiv finProdFinEquiv,
    ← Matrix.submatrix_mul_equiv _ _ finProdFinEquiv finProdFinEquiv finProdFinEquiv, bathLift]
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- The exact Haar charge for the normalized detached-root output with
o selected legs and c traced virtual legs. -/
theorem integral_detachedGaussianOutput_energy_le_at [NeZero D] (hD : 2 ≤ D) (p o c : ℕ) (hp : 0 < p) (ho : 0 < o)
    {k : ℂ} (hk : k ≠ 0) :
    let a := p * D ^ c
    let μ := law (Fin 1 × Fin (a * D ^ o))
    let f := fun g : Sample (Fin 1 × Fin (a * D ^ o)) => ∑ j : Fin ((D ^ 2 - 1) ^ o),
      ‖(detachedGaussianOutput a (D ^ o) g k *
        FrontierTracelessBasis.numberedObservable (FrontierTracelessBasis.directionsEquiv D o j)).trace‖ ^ 2
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤ (UniformFrontier.haar D p o c : ℝ) := by
  intro a μ f
  have hA : 1 ≤ a := Nat.mul_pos hp (pow_pos (NeZero.pos D) _)
  have hO : D ≤ D ^ o := by
    simpa using (Nat.pow_le_pow_right (NeZero.pos D) (show 1 ≤ o from ho))
  have hDim : 1 < a * D ^ o := by
    have h := Nat.mul_le_mul hA hO
    omega
  let e := Endpoint.ofBasis D a o ho hDim
  have hf : f = detachedAugmentedEnergy e := by
    funext g
    simp only [f, detachedAugmentedEnergy, e, Endpoint.ofBasis, detachedGaussianOutput_trace_readout _ _ _ hk]
    rfl
  rw [hf]
  have h := integral_detachedAugmentedEnergy_le e
  refine ⟨h.1, ?_⟩
  have hFactor : e.factor = (UniformFrontier.haar D p o c : ℝ) := by
    have hd : 1 ≤ D ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne D))
    simp [e, Endpoint.factor, Endpoint.Dim, Endpoint.ofBasis, UniformFrontier.haar,
      UniformFrontier.allRows, UniformFrontier.bathRows, Nat.cast_sub hd, a]
  exact h.2.trans_eq hFactor

theorem integral_detachedGaussianOutput_energy_le (p o c : ℕ) (hp : 0 < p) (ho : 0 < o)
    {k : ℂ} (hk : k ≠ 0) :
    let a := p * 5 ^ c
    let μ := law (Fin 1 × Fin (a * 5 ^ o))
    let f := fun g : Sample (Fin 1 × Fin (a * 5 ^ o)) => ∑ j : Fin (24 ^ o),
      ‖(detachedGaussianOutput a (5 ^ o) g k *
        FrontierFiveBasis.numberedObservable (FrontierFiveBasis.directionsEquiv o j)).trace‖ ^ 2
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤ FrontierFive.haarAt p o c := by
  intro a μ f
  obtain ⟨hi, hb⟩ := integral_detachedGaussianOutput_energy_le_at (D := 5) (by decide) p o c hp ho hk
  refine ⟨hi, hb.trans_eq ?_⟩
  norm_num [UniformFrontier.haar, UniformFrontier.allRows, UniformFrontier.bathRows,
    FrontierFive.haarAt, FrontierFive.allRows, FrontierFive.bathRows]

end

end PEPSProofs.FrontierHaar

namespace PEPSProofs.FrontierFive.Cut

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian FrontierTracelessBasis
open scoped ComplexConjugate Matrix

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private def detachedSampleIndex {a b : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p))
    (fresh : Fin 1 ≃ (c.FreshEdge x → Fin D)) :
    Fin 1 × Fin (a * b) ≃ c.EndpointRows ⟨x, hx⟩ D p × c.EndpointColumns ⟨x, hx⟩ D :=
  (Equiv.prodComm _ _).trans
    ((((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans (out.prodCongr bath)).prodCongr
      fresh).trans (c.selectedRootSampleIndex x hx))

private def detachedSample {a b : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p))
    (fresh : Fin 1 ≃ (c.FreshEdge x → Fin D)) :
    gaussianGraphSiteSample G D p x ≃ₗᵢ[ℝ] Sample (Fin 1 × Fin (a * b)) :=
  (c.endpointSampleIsometry ⟨x, hx⟩).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (((c.detachedSampleIndex x hx out bath fresh).prodCongr (Equiv.refl (Fin 2))).symm))

private theorem detachedSample_measurePreserving {a b : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p))
    (fresh : Fin 1 ≃ (c.FreshEdge x → Fin D)) :
    MeasurePreserving (c.detachedSample x hx out bath fresh)
      (gaussianGraphSiteLaw G D p x) (law (Fin 1 × Fin (a * b))) :=
  ⟨(c.detachedSample x hx out bath fresh).continuous.measurable, stdGaussian_map _⟩

private theorem detachedSample_coordinate {a b : ℕ} (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (out : Fin b ≃ (c.RootSelectedEdge x → Fin D))
    (bath : Fin a ≃ ((c.RootTracedEdge x → Fin D) × Fin p))
    (fresh : Fin 1 ≃ (c.FreshEdge x → Fin D)) (g : gaussianGraphSiteSample G D p x)
    (i : Fin 1) (j : Fin b × Fin a) :
    coordinate (i, finProdFinEquiv (j.2, j.1)) (c.detachedSample x hx out bath fresh g) =
      coordinate (c.selectedRootSampleIndex x hx ((out.prodCongr bath) j, fresh i))
        (c.endpointSampleIsometry ⟨x,hx⟩ g) := by
  have hIndex : c.detachedSampleIndex x hx out bath fresh (i, finProdFinEquiv (j.2, j.1)) =
      c.selectedRootSampleIndex x hx ((out.prodCongr bath) j, fresh i) := by
    simp only [detachedSampleIndex, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.eta]
  have hReal (t : Fin 2) :
      c.detachedSample x hx out bath fresh g ((i, finProdFinEquiv (j.2, j.1)), t) =
        c.endpointSampleIsometry ⟨x,hx⟩ g (c.selectedRootSampleIndex x hx ((out.prodCongr bath) j, fresh i), t) := by
    change c.endpointSampleIsometry ⟨x,hx⟩ g
      (c.detachedSampleIndex x hx out bath fresh (i, finProdFinEquiv (j.2, j.1)), t) = _
    rw [hIndex]
  simp only [coordinate_apply, hReal]

private theorem bathChannel_one_submatrix {I I' O O' B B' : Type*} [Fintype I] [Fintype I']
    [Fintype B] [Fintype B'] [DecidableEq I] [DecidableEq I'] (L : Matrix (O × B) I ℂ)
    (out : O' ≃ O) (bath : B' ≃ B) (fresh : I' ≃ I) :
    bathChannel (L.submatrix (out.prodCongr bath) fresh) 1 = (bathChannel L 1).submatrix out out := by
  let C := L.submatrix (out.prodCongr bath) fresh
  change (C * (1 : Matrix I' I' ℂ) * Cᴴ).partialTraceRight =
    ((L * (1 : Matrix I I ℂ) * Lᴴ).partialTraceRight).submatrix out out
  simp only [Matrix.mul_one, Matrix.conjTranspose_submatrix,
    C, Matrix.submatrix_mul_equiv L Lᴴ _ fresh _]
  exact Matrix.partialTraceRight_submatrix_prod_equiv out.symm bath.symm _

private theorem normalizedBathChannel_one_submatrix {I I' O O' B B' : Type*} [Fintype I] [Fintype I']
    [Fintype O] [Fintype O'] [Fintype B] [Fintype B'] [DecidableEq I] [DecidableEq I']
    (L : Matrix (O × B) I ℂ) (out : O' ≃ O) (bath : B' ≃ B) (fresh : I' ≃ I) :
    let R := bathChannel L 1
    let R' := bathChannel (L.submatrix (out.prodCongr bath) fresh) 1
    (R.trace⁻¹ • R).submatrix out out = R'.trace⁻¹ • R' := by
  intro R R'
  have h : R' = R.submatrix out out := bathChannel_one_submatrix L out bath fresh
  rw [Matrix.submatrix_smul, h, Matrix.trace_submatrix_equiv]
  rfl

open Classical in
private theorem detachedEnergy_numbered [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (R : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ) :
    let o := (c.profile x).1
    let out := c.rootSelectedNumberingAt x hx D
    (∑ j : c.RootSelectedEdge x → Direction D, ‖(R * indexedObservable j).trace‖ ^ 2) =
      ∑ j : Fin ((D ^ 2 - 1) ^ o), ‖(R.submatrix out out * numberedObservable (directionsEquiv D o j)).trace‖ ^ 2 := by
  intro o out
  let J := (directionsEquiv D o).trans ((c.rootSelectedOrder x hx).arrowCongr (Equiv.refl (Direction D)))
  rw [← J.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [← c.rootNumberedObservableAt x hx D (directionsEquiv D o j),
    Matrix.submatrix_mul_equiv _ _ _ out _, Matrix.trace_submatrix_equiv]
  rfl

open Classical in
set_option maxHeartbeats 900000 in
private theorem detachedGraphNormalized_eq [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p)
    (fresh : Fin 1 ≃ (c.FreshEdge x → Fin D)) :
    let a := p * D ^ (c.profile x).2
    let b := D ^ (c.profile x).1
    let out := c.rootSelectedNumberingAt x hx D
    let bath := c.rootBathNumberingAt x hx D p
    let L := c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))
    let R := bathChannel L 1
    (R.trace⁻¹ • R).submatrix out out = FrontierHaar.detachedGaussianOutput a b
      (c.detachedSample x hx out bath fresh (z x)) (↑(Real.sqrt p) : ℂ)⁻¹ := by
  intro a b out bath L R
  let g := c.detachedSample x hx out bath fresh (z x)
  let k := (↑(Real.sqrt p) : ℂ)⁻¹
  have hL : L.submatrix (out.prodCongr bath) fresh = k • FrontierHaar.detachedGaussianRows a b g := by
    ext j i
    rw [Matrix.submatrix_apply]
    unfold L
    rw [c.selectedRootRows_gaussian_coordinate]
    simp only [Matrix.smul_apply, smul_eq_mul, FrontierHaar.detachedGaussianRows, Matrix.of_apply, g, k,
      c.detachedSample_coordinate]
  change (R.trace⁻¹ • R).submatrix out out = FrontierHaar.detachedGaussianOutput a b g k
  unfold R
  rw [normalizedBathChannel_one_submatrix L out bath fresh, hL]
  rfl

set_option maxHeartbeats 1000000 in
/-- The actual Gaussian PEPS root sample is bounded by the Haar charge for its
exposed selected and traced legs when there are no fresh input legs. -/
theorem gaussianDetachedRootEnergy_integral_le_at [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (h : c.freshNeighbors x = ∅) (hp : 0 < p) (ho : 0 < (c.profile x).1) :
    Integrable (c.gaussianDetachedRootEnergy x hx) (gaussianGraphSiteLaw G D p x) ∧
      (∫ g, c.gaussianDetachedRootEnergy x hx g ∂gaussianGraphSiteLaw G D p x) ≤
        (UniformFrontier.haar D p (c.profile x).1 (c.profile x).2 : ℝ) := by
  classical
  let _ : IsEmpty (c.FreshEdge x) := c.freshEdge_isEmpty_of_freshNeighbors_empty x h
  let fresh : Fin 1 ≃ (c.FreshEdge x → Fin D) := Equiv.ofUnique _ _
  let o := (c.profile x).1
  let a := p * D ^ (c.profile x).2
  let k := (↑(Real.sqrt p) : ℂ)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp)).ne')
  let f (g : Sample (Fin 1 × Fin (a * D ^ o))) := ∑ j : Fin ((D ^ 2 - 1) ^ o),
    ‖(FrontierHaar.detachedGaussianOutput a (D ^ o) g k * numberedObservable (directionsEquiv D o j)).trace‖ ^ 2
  let E := c.detachedSample x hx (c.rootSelectedNumberingAt x hx D) (c.rootBathNumberingAt x hx D p) fresh
  have hE := c.detachedSample_measurePreserving x hx (c.rootSelectedNumberingAt x hx D)
    (c.rootBathNumberingAt x hx D p) fresh
  have hEq : c.gaussianDetachedRootEnergy x hx = f ∘ E := by
    funext g
    let z := (gaussianGraphSplit G D p x).symm (0, g)
    let L := c.selectedRootRows x (c.activeRootChannelRows x hx (gaussianGraphRows z))
    let S := bathChannel L 1
    have hRoot : z x = g :=
      splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) x (0, g)
    have hR := c.detachedGraphNormalized_eq x hx z fresh
    dsimp only at hR
    rw [hRoot] at hR
    change (∑ j, ‖((S.trace⁻¹ • S) * indexedObservable j).trace‖ ^ 2) = f (E g)
    rw [c.detachedEnergy_numbered x hx (S.trace⁻¹ • S), hR]
  obtain ⟨hF, hBound⟩ := FrontierHaar.integral_detachedGaussianOutput_energy_le_at hD p o
    (c.profile x).2 hp ho hk
  change Integrable f (law (Fin 1 × Fin (a * D ^ o))) at hF
  rw [hEq]
  refine ⟨(hE.integrable_comp_emb E.toMeasurableEquiv.measurableEmbedding).mpr hF, ?_⟩
  rw [show (∫ g, (f ∘ E) g ∂gaussianGraphSiteLaw G D p x) =
      ∫ y, f y ∂law (Fin 1 × Fin (a * D ^ o)) from
    (show MeasurePreserving E.toMeasurableEquiv _ _ from hE).integral_comp' f]
  exact hBound

theorem gaussianDetachedRootEnergy_integral_le (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (h : c.freshNeighbors x = ∅) (hp : 0 < p) (ho : 0 < (c.profile x).1) :
    Integrable (c.gaussianDetachedRootEnergy x hx) (gaussianGraphSiteLaw G 5 p x) ∧
      (∫ g, c.gaussianDetachedRootEnergy x hx g ∂gaussianGraphSiteLaw G 5 p x) ≤
        FrontierFive.haarAt p (c.profile x).1 (c.profile x).2 := by
  simpa [UniformFrontier.haar, UniformFrontier.allRows, UniformFrontier.bathRows,
    FrontierFive.haarAt, FrontierFive.allRows, FrontierFive.bathRows, show (5 : ℝ) ^ 2 - 1 = 24 by norm_num] using
      (c.gaussianDetachedRootEnergy_integral_le_at (D := 5) (by decide) x hx h hp ho)

/-- A detached active root multiplies the actual child mean by its Haar charge. -/
theorem gaussianErrorMean_active_detached_at [NeZero D] (hD : 2 ≤ D) (hp : 1 < p)
    (c : Cut G) (x : V) (hsel : 0 < (c.profile x).1) (h : c.freshNeighbors x = ∅)
    (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U') :
    c.gaussianErrorMean (D := D) (p := p) U U' ≤
      (UniformFrontier.haar D p (c.profile x).1 (c.profile x).2 : ℝ) *
        (c.child x ∅ true).gaussianErrorMean (D := D) (p := p) U U' := by
  let hx := c.root_not_removed x hsel
  rw [c.gaussianErrorMean_detached_eq (D := D) x hx h hp U U' hU hU']
  exact mul_le_mul_of_nonneg_right (c.gaussianDetachedRootEnergy_integral_le_at (D := D) hD x hx h
    (by omega) hsel).2 (integral_nonneg (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end

end PEPSProofs.FrontierFive.Cut
