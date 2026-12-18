import PEPSProofs.CheckerboardLaplaceConditional

/-! The bare inverse second moment in fd:eq:checker6jointgram.
A rational tangent bound for the logarithmic derivative compares
the determinant with the existing gamma integral at k = 1/P. -/

open MeasureTheory Set QICLean.ComplexGaussian
open scoped ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I]

/-- Tangent comparison with a nonnegative remainder
eᵢ t² (P - eᵢ)² / (1 + t eᵢ). No strict positivity of eᵢ is needed. -/
theorem cbWard_resolvent (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + t * P) ≤ ∑ i, e i / (1 + t * e i) := by
  have hp : 0 ≤ P := hP ▸ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hd : 0 < 1 + t * P := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [Finset.sum_mul]
  calc
    _ = ∑ i, ((1 + 2 * t * P) * e i - t * e i ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hP]
      field_simp
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := he i
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + t * e i)]
      nlinarith only [mul_nonneg hi (sq_nonneg (t * (P - e i)))]

theorem cbWard_log_comparison (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) (hp : 0 < P) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t * P) / P ≤ ∑ i, Real.log (1 + t * e i) := by
  let g := fun x : ℝ ↦ (∑ i, Real.log (1 + x * e i)) - Real.log (1 + x * P) / P
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt g ((∑ i, e i / (1 + x * e i)) - 1 / (1 + x * P)) x := by
    have h (a : ℝ) (ha : 0 ≤ a) : HasDerivAt (fun y ↦ Real.log (1 + y * a))
        (a / (1 + x * a)) x := by
      simpa only [id_eq, one_mul] using (((hasDerivAt_id x).mul_const a).const_add 1).log
        (by change 1 + x * a ≠ 0; positivity)
    have hc := (h P hp.le).div_const P
    rw [div_right_comm, div_self hp.ne'] at hc
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ h (e i) (he i))).sub hc
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (cbWard_resolvent e he hs hP (interior_subset hx))
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa [g, sub_nonneg] using h

theorem cbWard_normalizer (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) (hp : 0 < P) {t : ℝ} (ht : 0 ≤ t) :
    checkerboardGaussianRayNormalizer e t ≤ (1 + t / P⁻¹) ^ (-P⁻¹) := by
  have h (i) : 0 < 1 + t * e i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  have hZ : 0 < checkerboardGaussianRayNormalizer e t :=
    Finset.prod_pos fun i _ ↦ inv_pos.mpr (h i)
  have hd : 0 < 1 + t * P := by positivity
  rw [div_inv_eq_mul, ← Real.log_le_log_iff hZ (Real.rpow_pos_of_pos hd _),
    Real.log_rpow hd, checkerboardGaussianRayNormalizer, Finset.prod_inv_distrib,
    Real.log_inv, Real.log_prod (fun i _ ↦ (h i).ne'), neg_mul, neg_le_neg_iff]
  simpa only [div_eq_inv_mul] using cbWard_log_comparison e he hs hP hp ht

theorem cbWard_purity_pos (e : I → ℝ) (hs : ∑ i, e i = 1) {P : ℝ} (hP : ∑ i, e i ^ 2 = P) :
    (∃ i, 0 < e i) ∧ 0 < P := by
  have h : ∃ i, 0 < e i := by
    by_contra! h
    have hn := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ h i
    linarith
  refine ⟨h, ?_⟩
  obtain ⟨i, hi⟩ := h
  rw [← hP]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos hi _⟩

/-- The unweighted Gaussian inverse moment, in the nonnegative integral.
In particular the conclusion also certifies finiteness. -/
theorem cbWard_inverse_lintegral (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) (hp : P < 1 / 2) :
    (∫⁻ g, ENNReal.ofReal ((checkerboardGaussianRayReadout e g ^ 2)⁻¹) ∂law I) ≤
      ENNReal.ofReal (1 / ((1 - P) * (1 - 2 * P))) := by
  obtain ⟨hpos, hp0⟩ := cbWard_purity_pos e hs hP
  have hk : 2 < P⁻¹ := (lt_inv_comm₀ (by norm_num) hp0).mpr (by simpa only [one_div] using hp)
  have hk' : 1 / ((1 - P) * (1 - 2 * P)) = (P⁻¹) ^ 2 / ((P⁻¹ - 1) * (P⁻¹ - 2)) := by
    have h₁ : 0 < 1 - P := by linarith
    have h₂ : 0 < 1 - 2 * P := by linarith
    field_simp
  have hTonelli := deletion_weighted_inverse_laplace (law I)
    (checkerboardGaussianRayReadout e) (fun _ ↦ 1) (checkerboardGaussianRayReadout_measurable e)
    measurable_const (checkerboardGaussianRayReadout_ae_pos he hpos)
  simp only [one_mul] at hTonelli
  rw [hTonelli, hk', ← deletion_scaled_reference_lintegral hk]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hat := (mem_Ioi.mp ht).le
  have hI : Integrable (fun g ↦ Real.exp (-(t * checkerboardGaussianRayReadout e g))) (law I) := by
    have hm := checkerboardGaussianRayReadout_measurable e
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
    have hn : 0 ≤ checkerboardGaussianRayReadout e g :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (he i) (sq_nonneg _)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hat hn))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact ENNReal.ofReal_le_ofReal ((checkerboardGaussianRayMass_eq he hat).le.trans
    (cbWard_normalizer e he hs hP hp0 hat))

/-- The F₂(P) bound in the paragraph following fd:eq:checker6jointgram.
The readout has a.e. positive denominator and an integrable inverse square. -/
theorem cbWard_inverse_second (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) (hp : P < 1 / 2) :
    let Y := checkerboardGaussianRayReadout e
    (∀ᵐ g ∂law I, 0 < Y g) ∧ Integrable (fun g ↦ (Y g ^ 2)⁻¹) (law I) ∧
    (∫ g, (Y g ^ 2)⁻¹ ∂law I) ≤ 1 / ((1 - P) * (1 - 2 * P)) := by
  intro Y
  have h := cbWard_inverse_lintegral e he hs hP hp
  have hm : Measurable Y := checkerboardGaussianRayReadout_measurable e
  have hn : 0 ≤ᵐ[law I] (fun g ↦ (Y g ^ 2)⁻¹) := ae_of_all _ fun g ↦ inv_nonneg.mpr (sq_nonneg _)
  have hI : Integrable (fun g ↦ (Y g ^ 2)⁻¹) (law I) :=
    ⟨(hm.pow_const 2).inv.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨checkerboardGaussianRayReadout_ae_pos he (cbWard_purity_pos e hs hP).1, hI, ?_⟩
  have h₁ : 0 < 1 - P := by linarith
  have h₂ : 0 < 1 - 2 * P := by linarith
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI hn]
  exact h

end PEPSProofs.ReadoutBorn
