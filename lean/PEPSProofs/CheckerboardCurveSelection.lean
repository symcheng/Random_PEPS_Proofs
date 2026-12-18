import PEPSProofs.CheckerboardCurveUniform

/-! Choose a block of the same Gaussian sample used by the reference trace. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {k n : ℕ} {pick : Sample (Fin n × I) → Sample (Fin k × I)}
  {row : Fin k → Fin n}

theorem cbCurve_pick_rotate
    (hc : ∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g)
    (E : unitaryGroup I ℂ) (S D : Matrix I I ℂ) (g : Sample (Fin n × I)) :
    cbCurveRows (cbWardConjugate E S) (cbWardConjugate E D) (pick (gaussianRotateRows n E g)) =
      cbCurveRows S D (pick g) := by
  have he : deletionGaussianRows (pick (gaussianRotateRows n E g)) =
      deletionGaussianRows (gaussianRotateRows k E (pick g)) := by
    ext r i
    simp only [deletionGaussianRows, hc, coordinate_gaussianRotateRows]
  have hd (A : Matrix I I ℂ) :
      deletionRowOutput A (pick (gaussianRotateRows n E g)) =
        deletionRowOutput A (gaussianRotateRows k E (pick g)) := by
    rw [deletionRowOutput, deletionRowOutput, he]
  simp only [cbCurveRows, hd, cbWardConjugate, checkerboardSignedRowOutput_rotate]

open scoped NNReal in
theorem cbCurve_pick_scale
    (hc : ∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g)
    (u : I → ℝ≥0) (S D : Matrix I I ℂ) (g : Sample (Fin n × I)) :
    let c := fun i ↦ (1 + (u i : ℝ))⁻¹
    cbCurveRows S D (pick (deletionGaussianScale (fun q ↦ u q.2) g)) =
      cbCurveRows (checkerboardWhitenedInput c S) (checkerboardWhitenedInput c D) (pick g) := by
  have hs {m : ℕ} (a : Sample (Fin m × I)) (s : Fin m) (i : I) :
      coordinate (s,i) (deletionGaussianScale (fun q ↦ u q.2) a) =
      ((Real.sqrt (1 + (u i : ℝ)))⁻¹ : ℝ) * coordinate (s,i) a := by
    rw [coordinate_apply, coordinate_apply]
    simp only [deletionGaussianScale, WithLp.ofLp_toLp, Complex.ofReal_mul]
    ring
  have he : deletionGaussianRows (pick (deletionGaussianScale (fun q ↦ u q.2) g)) =
      deletionGaussianRows (deletionGaussianScale (fun q ↦ u q.2) (pick g)) := by
    ext r i
    simp only [deletionGaussianRows, hc, hs]
  have hd (A : Matrix I I ℂ) :
      deletionRowOutput A (pick (deletionGaussianScale (fun q ↦ u q.2) g)) =
        deletionRowOutput A (deletionGaussianScale (fun q ↦ u q.2) (pick g)) := by
    rw [deletionRowOutput, deletionRowOutput, he]
  simp only [cbCurveRows, hd, checkerboardSignedRowOutput_scale u]

open scoped NNReal in
theorem cbCurve_selection_tilt (hp : MeasurePreserving pick (law (Fin n × I)) (law (Fin k × I)))
    (hc : ∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g)
    {U : Matrix I I ℂ} {v : I → ℝ} (hv : ∀ i, 0 ≤ v i)
    {E : unitaryGroup I ℂ} (hE : cbWardConjugate E U = cbCurveDiag v)
    (S D : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * cbCurveRead U g)) * cbCurveRows S D (pick g) ∂law (Fin n × I)) =
      cbCurveRowZ n v t * ∫ g, cbCurveRows (cbCurveTilted n v t (cbWardConjugate E S))
        (cbCurveTilted n v t (cbWardConjugate E D)) g ∂law (Fin k × I) := by
  have he (q : Fin n × I) : 0 ≤ cbCurveRepeat n v q :=
    div_nonneg (hv _) (Nat.cast_nonneg _)
  have hr (g : Sample (Fin n × I)) :
      cbCurveRead U g = checkerboardGaussianRayReadout (cbCurveRepeat n v) (gaussianRotateRows n E g) := by
    rw [← cbCurve_read_diagonal, ← hE, cbCurveRead, cbCurveRead, cbWardConjugate, checkerboardSignedRowOutput_rotate]
  let A := cbWardConjugate E S
  let B := cbWardConjugate E D
  have h := checkerboardGraphSpectral_tilt_reindex (gaussianRotateRows_measurePreserving n E)
    _ he hr ht (fun g ↦ cbCurveRows A B (pick g)) ((measurable_cbCurveRows A B).comp hp.measurable)
  simp only [A, B, cbCurve_pick_rotate hc] at h
  refine h.trans (congrArg (cbCurveRowZ n v t * ·) ?_)
  let u (i : I) : ℝ≥0 := ⟨t * (v i / n), mul_nonneg ht (div_nonneg (hv _) (Nat.cast_nonneg _))⟩
  have hu : (fun i ↦ (1 + (u i : ℝ))⁻¹) = checkerboardRayCovariance v (t / n) := by
    ext i
    change (1 + t * (v i / n))⁻¹ = (1 + t / n * v i)⁻¹
    ring_nf
  have hi := integral_map hp.measurable.aemeasurable
    ((measurable_cbCurveRows (k := k) (cbCurveTilted n v t A)
      (cbCurveTilted n v t B)).aestronglyMeasurable (μ := Measure.map _ (law (Fin n × I))))
  rw [hp.map_eq] at hi
  refine (integral_congr_ae (ae_of_all _ fun g ↦ ?_)).trans hi.symm
  exact (cbCurve_pick_scale hc u A B g).trans (by rw [hu]; rfl)

theorem cbCurve_selection_price (hk : 4 < k) (hn : 4 < n)
    (hp : MeasurePreserving pick (law (Fin n × I)) (law (Fin k × I)))
    (hc : ∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g)
    {U S D : Matrix I I ℂ} (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let f := fun g ↦ cbCurveRows S D (pick g) / cbCurveRead U g
    Integrable f (law (Fin n × I)) ∧
      (∫ g, f g ∂law (Fin n × I)) ≤ (CheckerboardStar.unconditionedPrice k n : ℝ) * ‖D‖ ^ 2 := by
  have hi := hp.integrable_comp_of_integrable (cbCurve_rows_integrable hk hS hs D)
  have hm := (measurable_cbCurveRows S D).comp hp.measurable
  have hy : Measurable (cbCurveRead (k := n) U) :=
    Complex.continuous_re.measurable.comp (measurable_cbTrace (measurable_cbCurveOutput U))
  refine cbCurve_reference_bound hi hm (fun g ↦ cbCurve_rows_nonneg hS D (pick g))
    hy (cbCurve_read_pos hn hU hu) (cbCurve_uniform_price (by omega : 3 < n) k (sq_nonneg _)) ?_
  intro t ht
  obtain ⟨E, hE⟩ := cbCurve_eigenbasis hU
  obtain ⟨ha, ha', hb, hb'⟩ := cbCurve_conjugate E hS hs hD hd
  have hv : ∑ i, hU.isHermitian.eigenvalues i = 1 := by
    simpa [hu, Complex.re_sum] using (congrArg Complex.re hU.isHermitian.trace_eq_sum_eigenvalues).symm
  have h := cbCurve_uniform_density (n := n) hk ha ha' hb hb' hU.eigenvalues_nonneg hv ht
  rw [cbWard_conjugate_norm] at h
  exact (cbCurve_selection_tilt hp hc hU.eigenvalues_nonneg hE S D ht).trans_le h

/-- The unmeasured root retains all rows, including both physical blocks. -/
theorem cbCurve_full_price (hk : 4 < k) {U S D : Matrix I I ℂ}
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let f := fun g ↦ cbCurveRows S D g / cbCurveRead U g
    Integrable f (law (Fin k × I)) ∧
      (∫ g, f g ∂law (Fin k × I)) ≤ (CheckerboardStar.unconditionedPrice k k : ℝ) * ‖D‖ ^ 2 := by
  exact cbCurve_selection_price (row := id) hk hk (MeasurePreserving.id _)
    (fun _ _ _ ↦ rfl) hU hu hS hs hD hd

omit [DecidableEq I] in
/-- A measured physical row is a slice of the full reference sample. -/
theorem cbCurve_block_of_selection {p : ℕ} (s : Fin p) {U S D : Matrix I I ℂ}
    {C : ℝ}
    (bound : ∀ (pick : Sample (Fin (p * k) × I) → Sample (Fin k × I)) (row : Fin k → Fin (p * k)),
      MeasurePreserving pick (law (Fin (p * k) × I)) (law (Fin k × I)) →
      (∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g) →
      let f := fun g ↦ cbCurveRows S D (pick g) / cbCurveRead U g
      Integrable f (law (Fin (p * k) × I)) ∧ (∫ g, f g ∂law (Fin (p * k) × I)) ≤ C) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun g ↦ cbCurveRows S D (closedRowBlock s g) / closedTracedProbe Uᵀ g
    Integrable f μ ∧
      (∫ g, f g ∂μ) ≤ C := by
  intro μ f
  let e : (Fin p × (Fin k × I)) ≃ Fin (p * k) × I :=
    (Equiv.prodAssoc (Fin p) (Fin k) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))
  let R := reindexSample e
  let pick' := fun g ↦ closedRowBlock s (reindexSample e.symm g)
  have hp := (closedRowBlock_measurePreserving s).comp (reindexSample_measurePreserving e.symm)
  have hc (g : Sample (Fin (p * k) × I)) (r : Fin k) (i : I) :
      coordinate (r, i) (pick' g) = coordinate (finProdFinEquiv (s,r), i) g := by
    rw [show pick' g = _ from rfl, coordinate_closedRowBlock, coordinate_reindexSample]
    rfl
  obtain ⟨hi, hl⟩ := bound pick' (fun r ↦ finProdFinEquiv (s,r)) hp hc
  let F := fun g ↦ cbCurveRows S D (pick' g) / cbCurveRead U g
  have he : f = F ∘ R := by
    funext g
    have hr : reindexSample e.symm (R g) = g := by
      ext ⟨q, i⟩
      simp [R, reindexSample, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
    simp only [F, f, Function.comp_apply, pick', hr, cbCurveRead, cbCurve_probe]
    rfl
  rw [he]
  have hR := reindexSample_measurePreserving e
  refine ⟨hR.integrable_comp_of_integrable hi, ?_⟩
  have hi' : Integrable F ((law (Fin p × (Fin k × I))).map R) := by
    unfold R
    rw [hR.map_eq]
    exact hi
  exact (integral_map hR.measurable.aemeasurable hi'.aestronglyMeasurable).symm.trans_le
    (by unfold R at *; rw [hR.map_eq]; exact hl)

theorem cbCurve_block_price {p : ℕ} (s : Fin p) (hk : 4 < k) {U S D : Matrix I I ℂ}
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun g ↦ cbCurveRows S D (closedRowBlock s g) / closedTracedProbe Uᵀ g
    Integrable f μ ∧
      (∫ g, f g ∂μ) ≤ (CheckerboardStar.unconditionedPrice k (p * k) : ℝ) * ‖D‖ ^ 2 := by
  have hn : 4 < p * k :=
    hk.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Fin.neZero s).out))
  exact cbCurve_block_of_selection s fun _ _ hp hc ↦
    cbCurve_selection_price hk hn hp hc hU hu hS hs hD hd

omit [DecidableEq I] in
/-- Increasing the number of equally weighted rows decreases the
Laplace normalizer. Zero eigenvalues are allowed. -/
theorem HigherWard.rowZ_antitone (hk : 0 < k) (hkn : k ≤ n)
    {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) :
    cbCurveRowZ n v t ≤ cbCurveRowZ k v t := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn' := hk'.trans_le hkn'
  have h (i : I) : (1 + t * (v i / k)) ^ k ≤ (1 + t * (v i / n)) ^ n := by
    have hi := hv i
    have hs : 0 ≤ t * (v i / n) := by positivity
    have hle := one_add_mul_self_le_rpow_one_add (neg_nonpos.mpr zero_le_one |>.trans hs)
      ((one_le_div hk').mpr hkn')
    rw [show (n : ℝ) / k * (t * (v i / n)) = t * (v i / k) by field_simp] at hle
    have hp := pow_le_pow_left₀ (by positivity) hle k
    rwa [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hk'.ne',
      Real.rpow_natCast] at hp
  simp only [cbCurveRowZ, checkerboardGaussianRayNormalizer, Fintype.prod_prod_type,
    cbCurveRepeat, prod_const, card_univ, Fintype.card_fin, ← prod_pow, inv_pow]
  exact prod_le_prod₀ (fun i _ ↦ by have := hv i; positivity)
    fun i _ ↦ inv_anti₀ (by have := hv i; positivity) (h i)

/-- The selected six rows see the tilt at t/n. Bound that tilt by
the twelve-row tilt before using the integral estimate. -/
theorem HigherWard.six_tilt (hn : 12 ≤ n)
    {S D : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1)
    (hD : D.IsHermitian) (hd : D.trace = 0)
    {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (hv₁ : ∑ i, v i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, cbCurveRows (cbCurveTilted n v t S) (cbCurveTilted n v t D) g ∂law (Fin 6 × I)) ≤
      cbCurveTilt (‖S‖ ^ 2) (∑ i, v i ^ 2) t * ‖D‖ ^ 2 := by
  have ha : 0 ≤ t / n := by positivity
  have hle : t / n ≤ t / 12 := div_le_div_of_nonneg_left ht (by norm_num)
    (by exact_mod_cast hn)
  obtain ⟨hb, hd', hσ, ht', hp⟩ := cbCurve_normalized hv ha hS hs
  have hm := add_le_add_right (mul_le_mul_of_nonneg_right hle
    (Real.sqrt_nonneg (‖S‖ ^ 2 * ∑ i, v i ^ 2))) 1
  have hu := FrontierHaar.frobenius_sq_le_one_of_density _ hσ ht'
  have hr := (cbCurve_radial_six hσ ht').bound
  have hr₀ := (cbCurve_quadratic ⟨sq_nonneg _, hu⟩).1
  have hl := (cbCurve_normalized_rows (by decide : 4 < 6) cbCurve_trace_one_six
    hS hs hD hd hv hv₁ ha hσ).2
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine le_trans ?_ (cbCurve_envelope ht ⟨sq_nonneg _, hu⟩ (hd'.trans hm)
    (hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) (sq_nonneg _))))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr (inv_pos.mpr hb).le)
    (by gcongr) (by positivity) (mul_nonneg (inv_pos.mpr hb).le hr₀)

/-- The same Gaussian sample supplies the six selected rows and the
full denominator. Only the reference normalizer is replaced by a
twelve-row upper bound, keeping both input purities explicit. -/
theorem HigherWard.selected_price (hn : 12 ≤ n)
    {pick : Sample (Fin n × I) → Sample (Fin 6 × I)} {row : Fin 6 → Fin n}
    (hp : MeasurePreserving pick (law (Fin n × I)) (law (Fin 6 × I)))
    (hc : ∀ g r i, coordinate (r, i) (pick g) = coordinate (row r, i) g)
    {U S D : Matrix I I ℂ} (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let f := fun g ↦ cbCurveRows S D (pick g) / cbCurveRead U g
    Integrable f (law (Fin n × I)) ∧
      (∫ g, f g ∂law (Fin n × I)) ≤ cbCurveSeries (‖S‖ ^ 2) (‖U‖ ^ 2) * ‖D‖ ^ 2 := by
  have hi := hp.integrable_comp_of_integrable (cbCurve_rows_integrable (by decide : 4 < 6) hS hs D)
  have hm := (measurable_cbCurveRows S D).comp hp.measurable
  have hy : Measurable (cbCurveRead (k := n) U) :=
    Complex.continuous_re.measurable.comp (measurable_cbTrace (measurable_cbCurveOutput U))
  have hv : ∑ i, hU.isHermitian.eigenvalues i = 1 := by
    simpa [hu, Complex.re_sum] using (congrArg Complex.re hU.isHermitian.trace_eq_sum_eigenvalues).symm
  have hq : ∑ i, hU.isHermitian.eigenvalues i ^ 2 = ‖U‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hU.isHermitian.eq, ← pow_two,
      hU.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨he, he₁, he₂⟩ := cbCurve_repeat (by decide : 3 ≤ 12) hU.eigenvalues_nonneg hv hq
  rw [Nat.cast_ofNat] at he₂
  have ht₁ := cbCurve_tilt he he₁ he₂ (FrontierHaar.frobenius_sq_le_one_of_density _ hU hu)
    (sq_nonneg ‖S‖)
  rw [mul_comm _ (‖D‖ ^ 2)]
  refine cbCurve_reference_bound hi hm (fun g ↦ cbCurve_rows_nonneg hS D (pick g))
    hy (cbCurve_read_pos (by omega) hU hu) (ht₁.scale (sq_nonneg ‖D‖)) ?_
  intro t ht
  obtain ⟨E, hE⟩ := cbCurve_eigenbasis hU
  obtain ⟨ha, ha', hb, hb'⟩ := cbCurve_conjugate E hS hs hD hd
  have hb₁ := six_tilt hn ha ha' hb hb' hU.eigenvalues_nonneg hv ht
  rw [cbWard_conjugate_norm, cbWard_conjugate_norm, hq] at hb₁
  refine (cbCurve_selection_tilt hp hc hU.eigenvalues_nonneg hE S D ht).trans_le ?_
  rw [mul_comm (‖D‖ ^ 2), mul_assoc, mul_left_comm (cbCurveTilt _ _ _)]
  have hM := checkerboardWhitenedInput_posSemidef
    (checkerboardRayCovariance hU.isHermitian.eigenvalues (t / n)) _ ha
  exact mul_le_mul (rowZ_antitone (by decide) hn hU.eigenvalues_nonneg ht) hb₁
    (integral_nonneg fun _ ↦ cbCurve_rows_nonneg hM _ _) (cbCurve_normalizer_nonneg he ht)

/-- The selected physical block and the traced probe are evaluated
on one draw. This includes p = 2 and every choice of physical label. -/
theorem HigherWard.block_price {p : ℕ} (hp : 2 ≤ p) (s : Fin p) {U S D : Matrix I I ℂ}
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let μ := law (Fin p × (Fin 6 × I))
    let f := fun g ↦ cbCurveRows S D (closedRowBlock s g) / closedTracedProbe Uᵀ g
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤ cbCurveSeries (‖S‖ ^ 2) (‖U‖ ^ 2) * ‖D‖ ^ 2 := by
  exact cbCurve_block_of_selection s fun _ _ hpc hc ↦
    selected_price (by omega : 12 ≤ p * 6) hpc hc hU hu hS hs hD hd

end PEPSProofs.ReadoutBorn
