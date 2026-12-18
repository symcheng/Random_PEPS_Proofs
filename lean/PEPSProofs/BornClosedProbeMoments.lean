import PEPSProofs.ReadoutCavityTrace
import PEPSProofs.ReadoutClosedCavity
import PEPSProofs.ReadoutDeletionEightGammaMoments
import Mathlib.Analysis.Convex.Deriv

/-! Closed virtual legs enlarge the number of Gaussian rows in a fully
traced insertion. This supplies the convex probe comparison used in the
sector-wise Hölder estimates for sparse and dense Born sampling. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem convex_lintegral_mixture_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (Y : J → Ω → ℝ) (hY : ∀ j, Measurable (Y j)) (hPos : ∀ᵐ x ∂μ, ∀ j, 0 < Y j x)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ConvexOn ℝ (Set.Ioi 0) f)
    (hn : ∀ x, 0 < x → 0 ≤ f x) {B : ℝ≥0∞}
    (hB : ∀ j, (∫⁻ x, ENNReal.ofReal (f (Y j x)) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (f (∑ j, w j * Y j x)) ∂μ) ≤ B := by
  calc
    _ ≤ ∫⁻ x, ∑ j, ENNReal.ofReal (w j) * ENNReal.ofReal (f (Y j x)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with x hx
      have hJ := hc.map_sum_le (t := Finset.univ) (w := w) (p := fun j ↦ Y j x)
        (fun j _ ↦ hw j) hsum (fun j _ ↦ hx j)
      simp only [smul_eq_mul] at hJ
      refine (ENNReal.ofReal_le_ofReal hJ).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hw j) (hn _ (hx j)))]
      exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_mul (hw j)
    _ = ∑ j, ENNReal.ofReal (w j) * ∫⁻ x, ENNReal.ofReal (f (Y j x)) ∂μ := by
      have hm (j : J) : Measurable (fun x ↦ ENNReal.ofReal (f (Y j x))) := (hf.comp (hY j)).ennreal_ofReal
      have hm' (j : J) : Measurable (fun x ↦ ENNReal.ofReal (w j) * ENNReal.ofReal (f (Y j x))) :=
        measurable_const.mul (hm j)
      rw [lintegral_finsetSum Finset.univ (fun j _ ↦ hm' j)]
      exact Finset.sum_congr rfl fun j _ ↦ lintegral_const_mul _ (hm j)
    _ ≤ ∑ j, ENNReal.ofReal (w j) * B := Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl (hB j)
    _ = B := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j), hsum, ENNReal.ofReal_one, one_mul]

/-- A trace-one positive Gaussian probe is a spectral mixture of column
means. Each column has the same Gaussian law, so Jensen applies without an
independence assumption on the terms of the mixture. -/
theorem gaussianProbeTrace_convex_lintegral_le_column {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 0 < p) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ConvexOn ℝ (Set.Ioi 0) f)
    (hn : ∀ x, 0 < x → 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f (gaussianProbeTrace (p := p) τ x)) ∂law (Fin p × I)) ≤
      ∫⁻ x, ENNReal.ofReal (f (gaussianColumnMean x)) ∂law (Fin p) := by
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  let μ := law (Fin p × I)
  have hD : (U : Matrix I I ℂ)ᴴ * τ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hsum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [ht, Complex.re_sum, w] using h.symm
  let Y (i : I) (x : Sample (Fin p × I)) := gaussianArrayColumns (gaussianRotateRows p U x) i
  have hY (i : I) : MeasurePreserving (Y i) μ (law (Fin p)) := by
    have he : MeasurePreserving (fun x : I → Sample (Fin p) ↦ x i) (gaussianColumnsLaw I p) (law (Fin p)) :=
      measurePreserving_eval _ i
    exact he.comp ((gaussianArrayColumns_measurePreserving p).comp (gaussianRotateRows_measurePreserving p U))
  have hPos : ∀ᵐ x ∂μ, ∀ i, 0 < gaussianColumnMean (Y i x) := by
    rw [ae_all_iff]
    intro i
    apply (hY i).quasiMeasurePreserving.ae (p := fun x ↦ 0 < gaussianColumnMean x)
    filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
    exact div_pos hx (Nat.cast_pos.mpr hp)
  have hm : Measurable (gaussianColumnMean : Sample (Fin p) → ℝ) :=
    (gaussianColumnEnergy_measurePreserving_gamma hp).measurable.div_const _
  have hEq (x : Sample (Fin p × I)) : gaussianProbeTrace τ x = ∑ i, w i * gaussianColumnMean (Y i x) := by
    rw [← gaussianProbeTrace_conjugate U τ x, hD, gaussianProbeTrace_diagonal]
    rfl
  simp_rw [hEq]
  exact convex_lintegral_mixture_le μ w hτ.eigenvalues_nonneg hsum (fun i x ↦ gaussianColumnMean (Y i x))
    (fun i ↦ hm.comp (hY i).measurable) hPos hf hc hn (fun i ↦
      ((hY i).lintegral_comp (hf.comp hm).ennreal_ofReal).le)

/-- A traced insertion with a maximally mixed closed register of size `d`
has the convex probe bound for `p * d` Gaussian rows. -/
theorem closedTracedProbe_convex_lintegral_le_column {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} (hd : 0 < p * d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ConvexOn ℝ (Set.Ioi 0) f)
    (hn : ∀ x, 0 < x → 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f (closedTracedProbe (p := p) (d := d) τ x)) ∂law (Fin p × (Fin d × I))) ≤
      ∫⁻ x, ENNReal.ofReal (f (gaussianColumnMean x)) ∂law (Fin (p * d)) := by
  let e : (Fin p × (Fin d × I)) ≃ Fin (p * d) × I :=
    (Equiv.prodAssoc (Fin p) (Fin d) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))
  have hm : Measurable (fun x : Sample (Fin (p * d) × I) ↦ ENNReal.ofReal (f (gaussianProbeTrace τ x))) :=
    (hf.comp (measurable_gaussianProbeTrace τ)).ennreal_ofReal
  change (∫⁻ x, (fun x : Sample (Fin (p * d) × I) ↦ ENNReal.ofReal (f (gaussianProbeTrace τ x)))
    (reindexSample e x) ∂law (Fin p × (Fin d × I))) ≤ _
  rw [(reindexSample_measurePreserving e).lintegral_comp hm]
  exact gaussianProbeTrace_convex_lintegral_le_column hd τ hτ ht hf hc hn

/-- Inserting a maximally mixed closed register in the matrix is the same
probe as merging physical and closed rows in the Gaussian sample. -/
theorem gaussianProbeTrace_closedDensity {I : Type*} [Fintype I] {p d : ℕ} (τ : Matrix I I ℂ)
    (x : Sample (Fin p × (Fin d × I))) :
    gaussianProbeTrace (closedDensity τ d) x = closedTracedProbe τ x := by
  have hGram : weightedClosedGram (fun _ ↦ (p : ℝ)⁻¹) x = gaussianProbeMatrix x := by
    ext i j
    simp only [weightedClosedGram, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      gaussianProbeMatrix_apply, gaussianSiteEntry, ← Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    rfl
  rw [closedTracedProbe_eq_closedWeightedProbe, ← closedWeightedProbe_eq_trace, hGram, gaussianProbeTrace]

private theorem convexOn_born_rpow {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ s) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).differentiableAt.differentiableWithinAt
  · rw [Real.deriv_rpow_const']
    intro x hx
    exact ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt hx))).const_mul s
      ).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fun y : ℝ ↦ y ^ s)) x
    rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const, ← mul_assoc]
    have hx' : 0 < x := hx
    rcases hs with hs | hs
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hs (by linarith)) (Real.rpow_nonneg hx'.le _)
    · exact mul_nonneg (mul_nonneg (zero_le_one.trans hs) (sub_nonneg.mpr hs)) (Real.rpow_nonneg hx'.le _)

/-- The normalized unit-rate Gamma moment of a complex Gaussian column. -/
theorem gaussianColumnMean_rpow_lintegral_eq_gamma {p : ℕ} (hp : 0 < p) {s : ℝ}
    (hs : 0 < (p : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ s) ∂law (Fin p)) =
      ENNReal.ofReal (Real.Gamma ((p : ℝ) + s) / ((p : ℝ) ^ s * Real.Gamma p)) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hγ := gaussianColumnEnergy_measurePreserving_gamma hp
  let f (x : ℝ) := ENNReal.ofReal (x ^ s)
  have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
  have heq (x : Sample (Fin p)) : ENNReal.ofReal (gaussianColumnMean x ^ s) =
      ENNReal.ofReal (((p : ℝ)⁻¹) ^ s) * f (gaussianColumnEnergy x) := by
    have hE : 0 ≤ gaussianColumnEnergy x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change _ = _ * ENNReal.ofReal (gaussianColumnEnergy x ^ s)
    rw [gaussianColumnMean, div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hp'.le) hE,
      ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hp'.le) _)]
  simp_rw [heq]
  have hfe : Measurable (fun x : Sample (Fin p) ↦ f (gaussianColumnEnergy x)) := hf.comp hγ.measurable
  rw [lintegral_const_mul _ hfe, hγ.lintegral_comp hf]
  change ENNReal.ofReal (((p : ℝ)⁻¹) ^ s) * (∫⁻ x, ENNReal.ofReal (x ^ s) ∂gammaMeasure p 1) = _
  rw [readoutGamma_rpow_lintegral hp' hs, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hp'.le) _),
    Real.inv_rpow hp'.le]
  congr 1
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc]

/-- The signed moment bound with a fully open cavity. This also gives the
bound for a root before the removal order has closed any legs. -/
theorem gaussianProbeTrace_rpow_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : 0 < p) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    {s : ℝ} (hc : s ≤ 0 ∨ 1 ≤ s) (hs : 0 < (p : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace (p := p) τ x ^ s) ∂law (Fin p × I)) ≤
      ENNReal.ofReal (Real.Gamma ((p : ℝ) + s) / ((p : ℝ) ^ s * Real.Gamma p)) := by
  refine (gaussianProbeTrace_convex_lintegral_le_column hp τ hτ ht
    (measurable_id'.pow_const _) (convexOn_born_rpow hc) (fun _ hx ↦ Real.rpow_nonneg hx.le _)).trans_eq ?_
  exact gaussianColumnMean_rpow_lintegral_eq_gamma hp hs

/-- Signed powers of the actual closed-register probe are controlled by
the normalized Gamma moment at shape `p * d`. -/
theorem gaussianProbeTrace_closedDensity_rpow_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} (hd : 0 < p * d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    {s : ℝ} (hc : s ≤ 0 ∨ 1 ≤ s) (hs : 0 < ((p * d : ℕ) : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace (closedDensity τ d) x ^ s) ∂law (Fin p × (Fin d × I))) ≤
      ENNReal.ofReal (Real.Gamma (((p * d : ℕ) : ℝ) + s) / (((p * d : ℕ) : ℝ) ^ s * Real.Gamma (p * d : ℕ))) := by
  simp_rw [gaussianProbeTrace_closedDensity]
  refine (closedTracedProbe_convex_lintegral_le_column hd τ hτ ht
    (measurable_id'.pow_const _) (convexOn_born_rpow hc) (fun _ hx ↦ Real.rpow_nonneg hx.le _)).trans_eq ?_
  exact gaussianColumnMean_rpow_lintegral_eq_gamma hd hs

/-- For a trace-one physical effect, convex averaging over its physical
weights still gives the Gamma bound with one row per closed virtual label. -/
theorem closedWeightedProbe_rpow_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} (hd : 0 < d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (w : Fin p → ℝ) (hw : ∀ a, 0 ≤ w a) (hwSum : ∑ a, w a = 1)
    {s : ℝ} (hc : s ≤ 0 ∨ 1 ≤ s) (hs : 0 < (d : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (closedWeightedProbe (d := d) τ w x ^ s) ∂law (Fin p × (Fin d × I))) ≤
      ENNReal.ofReal (Real.Gamma ((d : ℝ) + s) / ((d : ℝ) ^ s * Real.Gamma d)) := by
  let μ := law (Fin p × (Fin d × I))
  let Y (a : Fin p) (x : Sample (Fin p × (Fin d × I))) := gaussianProbeTrace τ (closedRowBlock a x)
  have hm (a : Fin p) : Measurable (Y a) :=
    (measurable_gaussianProbeTrace τ).comp (closedRowBlock_measurePreserving a).measurable
  have hj : ∀ᵐ x ∂μ, ∀ a, 0 < Y a x := by
    rw [ae_all_iff]
    intro a
    exact (closedRowBlock_measurePreserving (I := I) (d := d) a).quasiMeasurePreserving.ae
      (gaussianProbeTrace_ae_pos_of_pos hd τ hτ ht)
  change (∫⁻ x, ENNReal.ofReal ((∑ a, w a * Y a x) ^ s) ∂μ) ≤ _
  apply convex_lintegral_mixture_le μ w hw hwSum Y hm hj
    (measurable_id'.pow_const _) (convexOn_born_rpow hc) (fun _ hx ↦ Real.rpow_nonneg hx.le _)
  intro a
  change (∫⁻ x, (fun y : Sample (Fin d × I) ↦ ENNReal.ofReal (gaussianProbeTrace τ y ^ s))
    (closedRowBlock a x) ∂μ) ≤ _
  rw [(closedRowBlock_measurePreserving a).lintegral_comp
    ((measurable_gaussianProbeTrace τ).pow_const _).ennreal_ofReal]
  exact gaussianProbeTrace_rpow_lintegral_le_gamma hd τ hτ ht hc hs

/-- Relabeling the virtual coordinates in both factors preserves the
probe pointwise. -/
theorem gaussianProbeTrace_reindex {I J : Type*} [Fintype I] [Fintype J] {p : ℕ}
    (e : I ≃ J) (τ : Matrix I I ℂ) (x : Sample (Fin p × I)) :
    gaussianProbeTrace (τ.submatrix e.symm e.symm) (reindexSample ((Equiv.refl (Fin p)).prodCongr e) x) =
      gaussianProbeTrace τ x := by
  have hM : gaussianProbeMatrix (reindexSample ((Equiv.refl (Fin p)).prodCongr e) x) =
      (gaussianProbeMatrix x).submatrix e.symm e.symm := by
    ext i j
    simp [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_reindexSample]
  rw [gaussianProbeTrace, hM, Matrix.submatrix_mul_equiv]
  exact congrArg Complex.re (e.symm.sum_comp (fun i ↦ (τ * gaussianProbeMatrix x) i i))

/-- The actual graph cavity with `S.card` inactive neighboring legs has
the signed Gamma bound at shape `p * D ^ S.card`. -/
theorem cavityState_closedProbe_rpow_lintegral_le_gamma {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ} (hp : 0 < p) (hD : D ≠ 0)
    (M : SiteOperators G D) (v : V) (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ ∃ f : IncidentEdge G w, e.val = f.val ∧ M w = 1)
    (hM : (cavityState M v).PosSemidef) (ht : (cavityState M v).trace = 1)
    {s : ℝ} (hc : s ≤ 0 ∨ 1 ≤ s) (hs : 0 < ((p * D ^ S.card : ℕ) : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace (cavityState M v) x ^ s) ∂law (Fin p × SiteIndex G D v)) ≤
      ENNReal.ofReal (Real.Gamma (((p * D ^ S.card : ℕ) : ℝ) + s) /
        (((p * D ^ S.card : ℕ) : ℝ) ^ s * Real.Gamma (p * D ^ S.card : ℕ))) := by
  classical
  obtain ⟨τ, hτ, htτ, hsplit⟩ := cavityState_closed_submatrix M v S hS
    (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hD⟩) hD hM ht
  have hCard : Fintype.card (ClosedConfig S D) = D ^ S.card := by simp [ClosedConfig]
  let closed : ClosedConfig S D ≃ Fin (D ^ S.card) := (Fintype.equivFin _).trans (finCongr hCard)
  let e : SiteIndex G D v ≃ Fin (D ^ S.card) × OpenConfig S D :=
    (closedOpenConfig S D).trans (closed.prodCongr (Equiv.refl _))
  have he : (cavityState M v).submatrix e.symm e.symm = closedDensity τ (D ^ S.card) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have h := congrArg (fun A : Matrix _ _ ℂ ↦ A (closed.symm i, j) (closed.symm k, l)) hsplit
    simpa [e, closedDensity, Matrix.kronecker_apply, Matrix.one_apply, closed.symm.injective.eq_iff] using h
  let r := reindexSample ((Equiv.refl (Fin p)).prodCongr e)
  have hProbe (x : Sample (Fin p × SiteIndex G D v)) :
      gaussianProbeTrace (cavityState M v) x = gaussianProbeTrace (closedDensity τ (D ^ S.card)) (r x) := by
    rw [← he]
    exact (gaussianProbeTrace_reindex e (cavityState M v) x).symm
  simp_rw [hProbe]
  rw [(reindexSample_measurePreserving ((Equiv.refl (Fin p)).prodCongr e)).lintegral_comp
    ((measurable_gaussianProbeTrace (closedDensity τ (D ^ S.card))).pow_const _).ennreal_ofReal]
  exact gaussianProbeTrace_closedDensity_rpow_lintegral_le_gamma
    (Nat.mul_pos hp (pow_pos (Nat.pos_of_ne_zero hD) _)) τ hτ htτ hc hs

end PEPSProofs.ReadoutBorn
