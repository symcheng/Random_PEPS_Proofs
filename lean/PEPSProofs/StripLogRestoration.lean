import PEPSProofs.ReadoutDeletionNearHalfSingleMoments

/-! Two-sided bounds for restoring a set of sites in the original Gaussian
law. Using the unconditioned insertion ratios gives a uniform inverse
cost (p/(p-1)) per restored site. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs

open ReadoutBorn (gaussianProbeTrace_inverse_integral_power)

private theorem lintegral_gaussianColumnMean {p : ℕ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x) ∂law (Fin p)) = 1 := by
  have h := gaussianColumn_mean_eq_one hp
  have hn (x : Sample (Fin p)) : 0 ≤ gaussianColumnMean x := by
    unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ hn), h.2, ENNReal.ofReal_one]

/-- A fresh Gaussian probe of a positive trace-one cavity has mean one. -/
theorem lintegral_gaussianProbeTrace_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 0 < p) (τ : Matrix ι ι ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace (p := p) τ x) ∂law (Fin p × ι)) = 1 := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  let μ := law (Fin p × ι)
  let Y (i : ι) (x : Sample (Fin p × ι)) := gaussianArrayColumns (gaussianRotateRows p U x) i
  have hD : (U : Matrix ι ι ℂ)ᴴ * τ * (U : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hsum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [htr, Complex.re_sum, w] using h.symm
  have hY (i : ι) : MeasurePreserving (Y i) μ (law (Fin p)) :=
    (measurePreserving_eval _ i).comp
      ((gaussianArrayColumns_measurePreserving p).comp (gaussianRotateRows_measurePreserving p U))
  have hMeas : Measurable (fun x : Sample (Fin p) ↦ ENNReal.ofReal (gaussianColumnMean x)) := by
    unfold gaussianColumnMean gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  have hw (i : ι) : 0 ≤ w i := hτ.eigenvalues_nonneg i
  have hnorm (x : Sample (Fin p)) : 0 ≤ gaussianColumnMean x := by
    unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  have hEq (x : Sample (Fin p × ι)) : ENNReal.ofReal (gaussianProbeTrace τ x) =
      ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (gaussianColumnMean (Y i x)) := by
    rw [← gaussianProbeTrace_conjugate U τ x, hD, gaussianProbeTrace_diagonal]
    change ENNReal.ofReal (∑ i, w i * gaussianColumnMean (Y i x)) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw i) (hnorm _))]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw i)
  simp_rw [hEq]
  let f (i : ι) (x : Sample (Fin p × ι)) :=
    ENNReal.ofReal (w i) * ENNReal.ofReal (gaussianColumnMean (Y i x))
  change (∫⁻ x, ∑ i, f i x ∂μ) = 1
  have hf (i : ι) : Measurable (f i) := measurable_const.mul (hMeas.comp (hY i).measurable)
  rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hf i)]
  calc
    _ = ∑ i, ENNReal.ofReal (w i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold f
      have hYi : Measurable (fun x ↦ ENNReal.ofReal (gaussianColumnMean (Y i x))) :=
        hMeas.comp (hY i).measurable
      have hm : (∫⁻ x, ENNReal.ofReal (gaussianColumnMean (Y i x)) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (gaussianColumnMean x) ∂law (Fin p) :=
        (hY i).lintegral_comp hMeas
      rw [lintegral_const_mul _ hYi, hm, lintegral_gaussianColumnMean hp, mul_one]
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hsum, ENNReal.ofReal_one]

/-- The inverse cost of a fresh positive trace-one cavity probe. -/
theorem lintegral_gaussianProbeTrace_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 < p) (τ : Matrix ι ι ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    (∫⁻ x, ENNReal.ofReal ((gaussianProbeTrace (p := p) τ x)⁻¹) ∂law (Fin p × ι)) ≤
      ENNReal.ofReal ((p : ℝ) / (p - 1)) := by
  have h := gaussianColumn_inverse_mean hp
  have hn (x : Sample (Fin p)) : 0 ≤ (gaussianColumnMean x)⁻¹ := by
    unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  have hcol : (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-1 : ℝ)) ∂law (Fin p)) ≤
      ENNReal.ofReal ((p : ℝ) / (p - 1)) := by
    simp only [Real.rpow_neg_one]
    unfold gaussianColumnMean
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ hn), h.2]
  simpa only [Nat.cast_one, Real.rpow_neg_one] using
    gaussianProbeTrace_inverse_integral_power (zero_lt_one.trans hp) τ hτ htr 1 _ (by simpa using hcol)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

private theorem gaussianGraph_partialContraction_split_fresh (U : Finset V) (v : V) (hv : v ∉ U)
    (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v) :
    partialContraction (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U =
      partialContraction (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, b))) U := by
  have hEq : activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, a))) U =
      activityOperators (gaussianGraphRows ((gaussianGraphSplit G D p v).symm (r, b))) U := by
    funext w
    by_cases h : w ∈ U
    · have hn : w ≠ v := fun e ↦ hv (e ▸ h)
      have he (c : gaussianGraphSiteSample G D p v) :
          (gaussianGraphSplit G D p v).symm (r, c) w = r ⟨w, hn⟩ :=
        splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, c) ⟨w, hn⟩
      simp only [activityOperators, h, ite_true, activeGram, gaussianGraphRows, he]
    · simp only [activityOperators, h, ite_false]
  unfold partialContraction
  rw [hEq]

/-- The ratio for restoring the sites in the second activity set. -/
def gaussianRestorationRatio (U W : Finset V) (x : gaussianGraphSamples G D p) : ℝ :=
  partialContraction (gaussianGraphRows x) W / partialContraction (gaussianGraphRows x) U

@[fun_prop] theorem measurable_gaussianRestorationRatio (U W : Finset V) :
    Measurable (gaussianRestorationRatio (G := G) (D := D) (p := p) U W) :=
  (measurable_gaussianGraph_partialContraction W).div (measurable_gaussianGraph_partialContraction U)

private theorem gaussianRestorationRatio_nonneg (U W : Finset V) (x : gaussianGraphSamples G D p) :
    0 ≤ gaussianRestorationRatio U W x :=
  div_nonneg (partialContraction_nonneg _ W) (partialContraction_nonneg _ U)

private theorem gaussianRestorationRatio_split_fresh (U W : Finset V) (v : V)
    (hvU : v ∉ U) (hvW : v ∉ W) (r : gaussianGraphOutsideSamples G D p v)
    (a : gaussianGraphSiteSample G D p v) :
    gaussianRestorationRatio U W ((gaussianGraphSplit G D p v).symm (r, a)) =
      gaussianRestorationRatio U W ((gaussianGraphSplit G D p v).symm (r, 0)) := by
  unfold gaussianRestorationRatio
  rw [gaussianGraph_partialContraction_split_fresh W v hvW r a 0,
    gaussianGraph_partialContraction_split_fresh U v hvU r a 0]

private theorem gaussianRestorationRatio_mul (hD : D ≠ 0) (hp : 1 < p) (U W T : Finset V) :
    (fun x ↦ ENNReal.ofReal (gaussianRestorationRatio (G := G) (D := D) (p := p) U T x))
      =ᵐ[gaussianGraphLaw G D p]
    (fun x ↦ ENNReal.ofReal (gaussianRestorationRatio U W x) * ENNReal.ofReal (gaussianRestorationRatio W T x)) := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx
  rw [← ENNReal.ofReal_mul (gaussianRestorationRatio_nonneg U W x)]
  unfold gaussianRestorationRatio
  congr 1
  field_simp [(hx U).ne', (hx W).ne']

private theorem gaussianRestoration_fresh_moments [NeZero p] (hD : D ≠ 0) (hp : 1 < p)
    (U : Finset V) (v : V) (hv : v ∉ U) :
    let e := gaussianGraphSplit G D p v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ a, ENNReal.ofReal (gaussianRestorationRatio U (insert v U) (e.symm (r, a)))
        ∂gaussianGraphSiteLaw G D p v) = 1 ∧
      (∫⁻ a, ENNReal.ofReal (gaussianRestorationRatio (insert v U) U (e.symm (r, a)))
        ∂gaussianGraphSiteLaw G D p v) ≤ ENNReal.ofReal ((p : ℝ) / (p - 1)) := by
  let e := gaussianGraphSplit G D p v
  filter_upwards [gaussianGraph_partialContractionOutside_ae_pos (G := G) hD hp U v hv] with r hr
  let A := gaussianGraphRows (e.symm (r, 0))
  let τ := gaussianGraphCavityState A U v
  have hτ : τ.PosSemidef := gaussianGraphCavityState_posSemidef A U v
  have htr : τ.trace = 1 := gaussianGraphCavityState_trace_one A U v hv hr.ne'
  have hR (a : gaussianGraphSiteSample G D p v) :
      gaussianRestorationRatio U (insert v U) (e.symm (r, a)) = gaussianProbeTrace τ a :=
    gaussianGraph_readout_split_fresh U v hv hD r a
  have hinv (a : gaussianGraphSiteSample G D p v) :
      gaussianRestorationRatio (insert v U) U (e.symm (r, a)) = (gaussianProbeTrace τ a)⁻¹ := by
    rw [← hR a]
    exact (inv_div _ _).symm
  constructor
  · exact (lintegral_congr (fun a ↦ congrArg ENNReal.ofReal (hR a))).trans
      (lintegral_gaussianProbeTrace_eq_one (zero_lt_one.trans hp) τ hτ htr)
  · exact (lintegral_congr (fun a ↦ congrArg ENNReal.ofReal (hinv a))).trans_le
      (lintegral_gaussianProbeTrace_inv_le hp τ hτ htr)

private theorem lintegral_mul_fresh_le (v : V)
    (g f : gaussianGraphSamples G D p → ℝ≥0∞) (hg : Measurable g) (hf : Measurable f)
    (K : ℝ≥0∞)
    (hgOff : ∀ r a, g ((gaussianGraphSplit G D p v).symm (r, a)) =
      g ((gaussianGraphSplit G D p v).symm (r, 0)))
    (hK : ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ a, f ((gaussianGraphSplit G D p v).symm (r, a)) ∂gaussianGraphSiteLaw G D p v) ≤ K) :
    (∫⁻ x, g x * f x ∂gaussianGraphLaw G D p) ≤ (∫⁻ x, g x ∂gaussianGraphLaw G D p) * K := by
  let e := gaussianGraphSplit G D p v
  let μ := gaussianGraphOutsideLaw G D p v
  let ν := gaussianGraphSiteLaw G D p v
  let g₀ (r : gaussianGraphOutsideSamples G D p v) := g (e.symm (r, 0))
  have he := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v).symm e
  have hg₀ : Measurable g₀ := hg.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hf' : Measurable (fun z ↦ f (e.symm z)) := hf.comp e.symm.measurable
  have hg' : Measurable (fun z ↦ g (e.symm z)) := hg.comp e.symm.measurable
  have hIntegralG : (∫⁻ x, g x ∂gaussianGraphLaw G D p) = ∫⁻ r, g₀ r ∂μ := by
    rw [← he.lintegral_comp hg, lintegral_prod _ hg'.aemeasurable]
    refine lintegral_congr fun r ↦ ?_
    rw [show (∫⁻ a, g (e.symm (r, a)) ∂ν) = ∫⁻ _, g₀ r ∂ν from lintegral_congr (hgOff r)]
    simp [ν]
  calc
    _ = ∫⁻ r, g₀ r * (∫⁻ a, f (e.symm (r, a)) ∂ν) ∂μ := by
      have hm : Measurable (fun x ↦ g x * f x) := hg.mul hf
      have hm' : Measurable (fun z ↦ g (e.symm z) * f (e.symm z)) := hg'.mul hf'
      rw [← he.lintegral_comp hm, lintegral_prod _ hm'.aemeasurable]
      refine lintegral_congr fun r ↦ ?_
      change (∫⁻ a, g (e.symm (r, a)) * f (e.symm (r, a)) ∂ν) = _
      have hEg : ∀ a, g (e.symm (r, a)) = g₀ r := hgOff r
      simp_rw [hEg]
      have ha : Measurable (fun a ↦ f (e.symm (r, a))) :=
        hf'.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul _ ha
    _ ≤ ∫⁻ r, g₀ r * K ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hK] with r hr
      exact mul_le_mul' le_rfl hr
    _ = _ := by rw [lintegral_mul_const _ hg₀, hIntegralG]

/-- Restore disjoint sites one at a time. The mean restoration ratio is
bounded by one and the inverse cost grows by at most (p/(p-1)) per site. -/
theorem gaussianRestoration_moments [NeZero p] (hD : D ≠ 0) (hp : 1 < p)
    (U S : Finset V) (hdis : Disjoint S U) :
    let μ := gaussianGraphLaw G D p
    (∫⁻ x, ENNReal.ofReal (gaussianRestorationRatio U (U ∪ S) x) ∂μ) ≤ 1 ∧
    (∫⁻ x, ENNReal.ofReal (gaussianRestorationRatio (U ∪ S) U x) ∂μ) ≤
      (ENNReal.ofReal ((p : ℝ) / (p - 1))) ^ S.card := by
  let μ := gaussianGraphLaw G D p
  let K := ENNReal.ofReal ((p : ℝ) / (p - 1))
  induction S using Finset.induction_on with
  | empty =>
    have h : (∫⁻ x, ENNReal.ofReal (gaussianRestorationRatio U U x) ∂μ) = 1 := by
      have he : (fun x ↦ ENNReal.ofReal (gaussianRestorationRatio U U x)) =ᵐ[μ] fun _ ↦ 1 := by
        filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx
        rw [gaussianRestorationRatio, div_self (hx U).ne', ENNReal.ofReal_one]
      rw [lintegral_congr_ae he]
      simp [μ]
    simpa only [Finset.union_empty, Finset.card_empty, pow_zero] using And.intro h.le h.le
  | @insert v S hvS ih =>
    obtain ⟨hvU, hSU⟩ := Finset.disjoint_insert_left.mp hdis
    let W := U ∪ S
    have hvW : v ∉ W := by simp [W, hvU, hvS]
    have hprev := ih hSU
    have hfresh := gaussianRestoration_fresh_moments (G := G) hD hp W v hvW
    let r (A B : Finset V) (x : gaussianGraphSamples G D p) :=
      ENNReal.ofReal (gaussianRestorationRatio A B x)
    have hr (A B : Finset V) : Measurable (r A B) :=
      (measurable_gaussianRestorationRatio A B).ennreal_ofReal
    have hoff (A B : Finset V) (hA : v ∉ A) (hB : v ∉ B) :
        ∀ z a, r A B ((gaussianGraphSplit G D p v).symm (z, a)) =
          r A B ((gaussianGraphSplit G D p v).symm (z, 0)) :=
      fun z a ↦ congrArg ENNReal.ofReal (gaussianRestorationRatio_split_fresh A B v hA hB z a)
    have hF := lintegral_mul_fresh_le v (r U W) (r W (insert v W)) (hr U W) (hr W (insert v W))
      1 (hoff U W hvU hvW) (hfresh.mono fun _ h ↦ h.1.le)
    have hI := lintegral_mul_fresh_le v (r W U) (r (insert v W) W) (hr W U) (hr (insert v W) W)
      K (hoff W U hvW hvU) (hfresh.mono fun _ h ↦ h.2)
    rw [Finset.union_insert, Finset.card_insert_of_notMem hvS]
    refine ⟨?_, ?_⟩
    · change (∫⁻ x, r U (insert v W) x ∂μ) ≤ 1
      rw [lintegral_congr_ae (gaussianRestorationRatio_mul (G := G) hD hp U W (insert v W))]
      exact hF.trans (by simpa only [mul_one] using hprev.1)
    · change (∫⁻ x, r (insert v W) U x ∂μ) ≤ K ^ (S.card + 1)
      rw [lintegral_congr_ae (gaussianRestorationRatio_mul (G := G) hD hp (insert v W) W U)]
      have hreorder := lintegral_congr (μ := μ) (fun x ↦ mul_comm (r (insert v W) W x) (r W U x))
      exact hreorder.trans_le (hI.trans (by rw [pow_succ]; exact mul_le_mul' hprev.2 le_rfl))

private theorem measureReal_lt_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal K) :
    μ.real {x | t < f x} ≤ K / t := by
  have ht' : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hs : {x | t < f x} ⊆ {x | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} :=
    fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.le
  have hbound : μ {x | t < f x} ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) / ENNReal.ofReal t :=
    (measure_mono hs).trans (meas_ge_le_lintegral_div hf.ennreal_ofReal.aemeasurable
      ht' ENNReal.ofReal_ne_top)
  have hd := hbound.trans (ENNReal.div_le_div_right h _)
  rw [← ENNReal.ofReal_div_of_pos ht] at hd
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hK ht.le) hd

/-- Two-sided high-probability error of the log restoration ratio on the
original Gaussian law. The midpoint shift depends only on the number of
restored sites. -/
theorem gaussianRestoration_log_error [NeZero p] (hD : D ≠ 0) (hp : 1 < p)
    (U S : Finset V) (hdis : Disjoint S U) {η : ℝ} (hη : 0 < η) :
    let μ := gaussianGraphLaw G D p
    let shift := (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2
    μ.real {x | |Real.log (gaussianRestorationRatio U (U ∪ S) x) + shift| >
      shift + Real.log (2 / η)} ≤ η := by
  let μ := gaussianGraphLaw G D p
  let base := (p : ℝ) / (p - 1)
  let K := base ^ S.card
  let t := (2 : ℝ) / η
  let f := gaussianRestorationRatio (G := G) (D := D) (p := p) U (U ∪ S)
  let g := gaussianRestorationRatio (G := G) (D := D) (p := p) (U ∪ S) U
  let δ := (S.card : ℝ) * Real.log base / 2
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hb : 0 < base := by unfold base; positivity
  have hK : 0 < K := pow_pos hb _
  have ht : 0 < t := div_pos (by norm_num) hη
  have hKlog : Real.log K = 2 * δ := by
    unfold K δ
    rw [Real.log_pow]
    ring
  obtain ⟨hf, hg⟩ := gaussianRestoration_moments (G := G) hD hp U S hdis
  have hfProb : μ.real {x | t < f x} ≤ η / 2 := by
    have hf' : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one] using hf
    refine (measureReal_lt_le_of_lintegral μ (measurable_gaussianRestorationRatio U (U ∪ S))
      zero_le_one ht hf').trans_eq ?_
    norm_num [t, div_div_eq_mul_div]
  have hgProb : μ.real {x | K * t < g x} ≤ η / 2 := by
    have hg' : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal K := by
      change (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal (base ^ S.card)
      simpa only [ENNReal.ofReal_pow hb.le] using hg
    refine (measureReal_lt_le_of_lintegral μ (measurable_gaussianRestorationRatio (U ∪ S) U)
      hK.le (mul_pos hK ht) hg').trans_eq ?_
    dsimp only [t]
    field_simp [hK.ne', hη.ne']
  have hContain :
      {x | |Real.log (f x) + δ| > δ + Real.log t} ≤ᵐ[μ]
        ({x | t < f x} ∪ {x | K * t < g x}) := by
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx
    change (δ + Real.log t < |Real.log (f x) + δ|) → (t < f x ∨ K * t < g x)
    intro hbad
    by_contra! hout
    have hfx : 0 < f x := div_pos (hx (U ∪ S)) (hx U)
    have hinv : g x = (f x)⁻¹ := (inv_div _ _).symm
    have hhigh : Real.log (f x) ≤ Real.log t := Real.log_le_log hfx hout.1
    have hlow := Real.log_le_log (inv_pos.mpr hfx) (hinv ▸ hout.2)
    rw [Real.log_inv, Real.log_mul hK.ne' ht.ne', hKlog] at hlow
    exact hbad.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  change μ.real {x | |Real.log (f x) + δ| > δ + Real.log t} ≤ η
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hContain)).trans ?_
  exact (measureReal_union_le _ _).trans (by linarith only [hfProb, hgProb])

/-- Evaluate the normalized partial contraction and correct the log by the
midpoint of the two restoration bounds. -/
def restoredLogNormEstimate (A : SiteRows G D p) (S : Finset V) : ℝ :=
  Real.log ((p : ℝ) ^ Fintype.card V * (D : ℝ) ^ Fintype.card (ManyBody.Edge G) *
    partialContraction A (Finset.univ \ S)) -
      (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2

theorem restoredLogNormEstimate_error [NeZero p] (hD : D ≠ 0) (hp : 1 < p)
    (S : Finset V) {η : ℝ} (hη : 0 < η) :
    (gaussianGraphLaw G D p).real {x |
      |restoredLogNormEstimate (gaussianGraphRows x) S - Real.log (graphSquaredNorm (gaussianGraphRows x))| >
        (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2 + Real.log (2 / η)} ≤ η := by
  classical
  let U : Finset V := Finset.univ \ S
  have hS : Disjoint S U := Finset.disjoint_left.mpr fun _ hs hu ↦ (Finset.mem_sdiff.mp hu).2 hs
  have hUS : U ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have h := gaussianRestoration_log_error (G := G) hD hp U S hS hη
  simp only [hUS] at h
  let μ := gaussianGraphLaw G D p
  let C := (p : ℝ) ^ Fintype.card V * (D : ℝ) ^ Fintype.card (ManyBody.Edge G)
  have hC : 0 < C := by
    have hDp : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans hp)
    unfold C
    positivity
  have hEq : {x | |restoredLogNormEstimate (gaussianGraphRows x) S -
          Real.log (graphSquaredNorm (gaussianGraphRows x))| >
          (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2 + Real.log (2 / η)}
        =ᵐ[μ] {x | |Real.log (gaussianRestorationRatio U Finset.univ x) +
          (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2| >
          (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2 + Real.log (2 / η)} := by
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx
    have he : restoredLogNormEstimate (gaussianGraphRows x) S -
        Real.log (graphSquaredNorm (gaussianGraphRows x)) =
      -(Real.log (gaussianRestorationRatio U Finset.univ x) +
        (S.card : ℝ) * Real.log ((p : ℝ) / (p - 1)) / 2) := by
      rw [restoredLogNormEstimate, graphSquaredNorm_eq_partialContraction _ (NeZero.ne p) hD,
        gaussianRestorationRatio]
      change Real.log (C * partialContraction (gaussianGraphRows x) U) - _ -
        Real.log (C * partialContraction (gaussianGraphRows x) Finset.univ) = _
      rw [Real.log_mul hC.ne' (hx U).ne', Real.log_mul hC.ne' (hx Finset.univ).ne',
        Real.log_div (hx Finset.univ).ne' (hx U).ne']
      ring
    simp only [he, abs_neg]
  exact (measureReal_congr hEq).trans_le h

end PEPSProofs
