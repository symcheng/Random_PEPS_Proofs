import PEPSProofs.CheckerboardWardInverse
import PEPSProofs.CheckerboardWardPurity

/-! The unweighted inverse moment on the physical blocks
of fd:eq:checker6jointgram, before the traceless probe estimate. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)

variable {I : Type*} [Fintype I] {p : ℕ}

def cbWardRay (s : Fin p) (T U : Matrix I I ℂ) (θ : ℝ) (g : Sample (Fin p × (Fin 6 × I))) :=
  ∑ u, gaussianProbeTrace (checkerboardRootRayBlocks s T U T θ (1 - θ) 0 u) (closedRowBlock u g)

theorem cbWard_spectral_trace [DecidableEq I] (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let hB := checkerboardRootRayBlocks_posSemidef s T U T hT hU hT hθ.1
      (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
    (∑ q : Fin 6 × (I × Fin p), (6 : ℝ)⁻¹ * (hB q.2.2).isHermitian.eigenvalues q.2.1) = 1 := by
  intro hB
  let B := checkerboardRootRayBlocks s T U T θ (1 - θ) 0
  have he (u : Fin p) : (∑ i, (hB u).isHermitian.eigenvalues i) = (B u).trace.re := by
    simpa [Complex.re_sum, B] using (congrArg Complex.re (hB u).isHermitian.trace_eq_sum_eigenvalues).symm
  rw [Fintype.sum_prod_type]
  change (∑ _ : Fin 6, ∑ q : I × Fin p, (6 : ℝ)⁻¹ * (hB q.2).isHermitian.eigenvalues q.1) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.sum_prod_type_right]
  simp only [← Finset.mul_sum, he]
  have htr (u : Fin p) : (B u).trace.re = (1 - θ) * (p : ℝ)⁻¹ + if u = s then θ else 0 := by
    by_cases h : u = s <;>
      simp [B, checkerboardRootRayBlocks, h, trace_add, trace_smul, ht, hu, Complex.real_smul]
  simp only [htr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt s.isLt))
  field_simp
  ring

theorem cbWard_block_subhalf (hp : 1 < p) (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    cbWardBlockPurity s T U θ < 1 / 2 := by
  classical
  obtain ⟨hl, hr, hs⟩ := cbWard_weights hθ
  have h := (cbWard_purity_rows hp s T U hθ).2.trans (add_le_add
    (mul_le_of_le_one_right hl (FrontierHaar.frobenius_sq_le_one_of_density _ hT ht))
    (mul_le_of_le_one_right hr (FrontierHaar.frobenius_sq_le_one_of_density _ hU hu)))
  rw [hs] at h
  exact (h.trans (cbWard_zeta_range hθ).2).trans_lt (by norm_num)

/-- Apply F₂ to the joint denominator on the original physical blocks.
The same row rotation is used for every term in their sum. -/
theorem cbWard_block_inverse (hp : 1 < p) (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let P := cbWardBlockPurity s T U θ
    let ν := law (Fin p × (Fin 6 × I))
    let Y := cbWardRay s T U θ
    (∀ᵐ g ∂ν, 0 < Y g) ∧ Integrable (fun g ↦ (Y g ^ 2)⁻¹) ν ∧
      (∫ g, (Y g ^ 2)⁻¹ ∂ν) ≤ 1 / ((1 - P) * (1 - 2 * P)) := by
  classical
  intro P ν Y
  let B := checkerboardRootRayBlocks s T U T θ (1 - θ) 0
  let hB := checkerboardRootRayBlocks_posSemidef s T U T hT hU hT hθ.1
    (sub_nonneg.mpr hθ.2) (le_refl (0 : ℝ))
  let e := fun q : Fin 6 × (I × Fin p) ↦ (6 : ℝ)⁻¹ * (hB q.2.2).isHermitian.eigenvalues q.2.1
  obtain ⟨R, hR, he, heq⟩ := checkerboardRootRay_diagonalize (k := 6) B hB
  have hp : P < 1 / 2 := cbWard_block_subhalf hp s T U hT hU ht hu hθ
  obtain ⟨hpos, hI, hi⟩ := cbWard_inverse_second e he (cbWard_spectral_trace s T U hT hU ht hu hθ)
    (cbWard_spectral_purity s T U hT hU hθ) hp
  have hY : Y = checkerboardGaussianRayReadout e ∘ R := funext heq
  rw [hY]
  refine ⟨hR.quasiMeasurePreserving.ae hpos, hR.integrable_comp_of_integrable hI, ?_⟩
  have hM : AEStronglyMeasurable (fun g ↦ (checkerboardGaussianRayReadout e g ^ 2)⁻¹) (Measure.map R ν) := by
    rw [hR.map_eq]
    exact hI.aestronglyMeasurable
  have h := integral_map hR.measurable.aemeasurable hM
  rw [hR.map_eq] at h
  exact h.symm.le.trans hi

def cbWardRayPrice (s : Fin p) (T U : Matrix I I ℂ) (θ : ℝ) (keep : Bool) :=
  let P := cbWardBlockPurity s T U θ
  (1 + cbWardCorrection keep * P / (1 + P)) *
    ∫ g, (cbWardRay s T U θ g ^ 2)⁻¹ ∂law (Fin p × (Fin 6 × I))

theorem cbWard_ray_price (hp : 1 < p) (s : Fin p) (T U : Matrix I I ℂ)
    (hT : T.PosSemidef) (hU : U.PosSemidef) (ht : T.trace = 1) (hu : U.trace = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (keep : Bool) :
    0 ≤ cbWardRayPrice s T U θ keep ∧ cbWardRayPrice s T U θ keep ≤
      cbWardFactor (cbWardCorrection keep) (cbWardBlockPurity s T U θ) := by
  have hP := (cbWard_purity_rows hp s T U hθ).1
  have ha : 0 ≤ cbWardCorrection keep := by cases keep <;> norm_num [cbWardCorrection]
  have hm : 0 ≤ 1 + cbWardCorrection keep * cbWardBlockPurity s T U θ /
      (1 + cbWardBlockPurity s T U θ) := by positivity
  refine ⟨mul_nonneg hm (integral_nonneg fun g ↦ inv_nonneg.mpr (sq_nonneg _)), ?_⟩
  simpa only [cbWardRayPrice, cbWardFactor, ← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (cbWard_block_inverse hp s T U hT hU ht hu hθ).2.2 hm

theorem measurable_cbWardRayPrice {Ω : Type*} [MeasurableSpace Ω] (s : Fin p)
    {T U : Ω → Matrix I I ℂ} (hT : Measurable T) (hU : Measurable U) (θ : ℝ) (keep : Bool) :
    Measurable (fun z ↦ cbWardRayPrice s (T z) (U z) θ keep) := by
  let Ω' := Sample (Fin p × (Fin 6 × I))
  have hM (u : Fin p) (i j : I) :
      Measurable (fun z ↦ checkerboardRootRayBlocks s (T z) (U z) (T z) θ (1 - θ) 0 u i j) := by
    have ht := hT.eval_matrix (i := i) (j := j)
    have hu := hU.eval_matrix (i := i) (j := j)
    by_cases h : u = s <;> simp [checkerboardRootRayBlocks, h, Matrix.smul_apply] <;> fun_prop
  have hg (i j : I) : Measurable (fun g : Sample (Fin 6 × I) ↦ gaussianProbeMatrix g i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hY : Measurable (fun q : Ω × Ω' ↦ cbWardRay s (T q.1) (U q.1) θ q.2) := by
    unfold cbWardRay
    refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
    simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact Complex.continuous_re.measurable.comp (((hM u i j).comp measurable_fst).mul
      (((hg j i).comp (closedRowBlock_measurePreserving u).measurable).comp measurable_snd))
  have hp := measurable_cbWardBlockPurity s hT hU θ
  unfold cbWardRayPrice
  exact Measurable.mul (by fun_prop) (((hY.pow_const 2).inv).stronglyMeasurable.integral_prod_right'.measurable)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cbWardLocalRayPrice (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (hm : x ∈ H) (keep : Bool) (θ : ℝ) (h : H → Fin p) (z : gaussianGraphSamples G 6 p) :=
  cbWardRayPrice (h ⟨x, hm⟩) (cbWardActive c x hx H U h z) (cbWardFull c x hx U z) θ keep

theorem cbWard_inputs_ae_rows {D : ℕ} [NeZero D] (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G D p,
      let T := cbWardActive c x hx H U h z
      let F := cbWardFull c x hx U z
      T.PosSemidef ∧ F.PosSemidef ∧ T.trace = 1 ∧ F.trace = 1 := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (NeZero.ne D) hp,
    gaussianGraph_bornDefect_ae_pos (G := G) (NeZero.ne D) (by omega : p ≠ 0) H h] with z hz hr
  have hd (A : SiteRows G D p) (ha : 0 < partialContraction A U) :
      (cbWardInput c x hx A U).PosSemidef ∧ (cbWardInput c x hx A U).trace = 1 :=
    ⟨checkerboardRootInputCoefficient_posSemidef c x hx _ ((c.fullDeletion x).cutState_posSemidef A U),
      checkerboardRootInputCoefficient_trace c x hx A U
        (Cut.cutGram_trace_ne_zero_of_partialContraction_pos A U ha (c.fullDeletion x))⟩
  exact ⟨(hd _ (hr U)).1, (hd _ (hz U)).1, (hd _ (hr U)).2, (hd _ (hz U)).2⟩

theorem cbWard_inputs_ae (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (h : H → Fin 2) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 2,
      let T := cbWardActive c x hx H U h z
      let F := cbWardFull c x hx U z
      T.PosSemidef ∧ F.PosSemidef ∧ T.trace = 1 ∧ F.trace = 1 := by
  exact cbWard_inputs_ae_rows (by decide) c x hx H U h

theorem cbWard_local_ray_price (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U : Finset V)
    (hm : x ∈ H) (keep : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 p,
      0 ≤ cbWardLocalRayPrice c x hx H U hm keep θ h z ∧ cbWardLocalRayPrice c x hx H U hm keep θ h z ≤
        cbWardFactor (cbWardCorrection keep) (cbWardJoint c x hx H U hm θ h z) := by
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h] with z hz
  exact cbWard_ray_price hp (h ⟨x, hm⟩) _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hθ keep

set_option maxHeartbeats 900000 in
theorem cbWard_weighted_ray (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) :
    let μ := gaussianGraphLaw G 6 p
    let w := checkerboardInputScore (D := 6) (p := p) c x hx H U B keep h
    let r := cbWardLocalRayPrice c x hx H U hm keep θ h
    Integrable (fun z ↦ r z * w z) μ ∧
      (∫ z, r z * w z ∂μ) ≤
        ∫ z, cbWardFactor (cbWardCorrection keep) (cbWardJoint c x hx H U hm θ h z) * w z ∂μ := by
  intro μ w r
  let : NeZero p := ⟨by omega⟩
  have hA := measurable_cbWardActive c x hx H U h
  have hF : Measurable (cbWardFull (D := 6) (p := p) c x hx U) := measurable_cbWardInput c x hx U
  have hr : Measurable r := measurable_cbWardRayPrice (h ⟨x, hm⟩) hA hF θ keep
  have hw : Integrable w μ := (checkerboard_input_weighted (D := 6) hp c x hx H U B keep h).1
  have hn := cbWard_input_nonneg c x hx H U B keep h
  have hi := (cbWard_factor_compare μ keep hθ hw hn (measurable_cbWardNorm hA) (measurable_cbWardNorm hF)
    (measurable_cbWardBlockPurity (h ⟨x, hm⟩) hA hF θ)
    (ae_of_all _ fun z ↦ cbWard_input_range c x hx (bornDefectRows (gaussianGraphRows z) H h) U)
    (ae_of_all _ fun z ↦ cbWard_input_range c x hx (gaussianGraphRows z) U)
    (fun z ↦ cbWard_purity_rows hp _ _ _ hθ)).1
  have ha := cbWard_local_ray_price hp c x hx H U hm keep hθ h
  have hI : Integrable (fun z ↦ r z * w z) μ := by
    apply hi.mono' (hr.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [ha] with z hz
    exact (Real.norm_of_nonneg (mul_nonneg hz.1 (hn z))).le.trans
      (mul_le_mul_of_nonneg_right hz.2 (hn z))
  exact ⟨hI, integral_mono_ae hI hi (ha.mono fun z hz ↦ mul_le_mul_of_nonneg_right hz.2 (hn z))⟩

/-- The remaining probe estimate uses the exact unweighted inverse
moment of the mixed readout, for each fixed exterior. -/
def CheckerboardWardRayAngles (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) (R : ℝ) (p : ℕ := 2) : Prop :=
  let μ := gaussianGraphLaw G 6 p
  let w := checkerboardInputScore (D := 6) (p := p) c x hx H U B keep
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, cbWardMass μ (cbWardMixedScore c x hx H U B keep θ) ≤
    cbWardRow keep * (R * cbWardMass μ (fun h z ↦
      cbWardLocalRayPrice c x hx H U hm keep θ h z * w h z))

theorem cbWard_angles_of_ray (hp : 1 < p) (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)
    (hm : x ∈ H) (keep : Bool) {R : ℝ} (hR : 0 ≤ R)
    (h : CheckerboardWardRayAngles c x hx H U B hm keep R p) :
    CheckerboardWardAngles c x hx H U B hm keep R p := by
  intro θ hθ
  have hr : 0 ≤ cbWardRow keep := by cases keep <;> norm_num [cbWardRow]
  refine (h θ hθ).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR) hr)
  exact Finset.sum_le_sum fun j _ ↦ (cbWard_weighted_ray hp c x hx H U B hm keep hθ j).2

end PEPSProofs.ReadoutBorn
