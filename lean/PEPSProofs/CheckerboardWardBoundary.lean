import PEPSProofs.CheckerboardWardDeficit

/-! Differentiate the two boundary terms of fd:eq:checker6jointgram
on finite intervals. Both functions vanish at zero and have a favorable
sign at every right endpoint. -/

open MeasureTheory Set
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I]

def cbWardHead (e : I → ℝ) (t : ℝ) := t ^ 2 * checkerboardGaussianRayNormalizer e t

def cbWardDensity (e : I → ℝ) (t : ℝ) := t * checkerboardGaussianRayNormalizer e t

theorem cbWard_head_deriv (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cbWardHead e) (cbWardDensity e t * (2 - ∑ i, cbWardDeficit e t i)) t := by
  let Z := checkerboardGaussianRayNormalizer e
  have hp (i) : 0 < 1 + t * e i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  have hZ : 0 < Z t := Finset.prod_pos fun i _ ↦ inv_pos.mpr (hp i)
  have hd : DifferentiableAt ℝ Z t := by
    unfold Z checkerboardGaussianRayNormalizer
    refine DifferentiableAt.fun_finsetProd (f := fun i x ↦ (1 + x * e i)⁻¹) (u := Finset.univ) fun i _ ↦ ?_
    exact (show DifferentiableAt ℝ (fun x ↦ 1 + x * e i) t by fun_prop).inv (hp i).ne'
  have hs : -t * deriv Z t = (∑ i, cbWardDeficit e t i) * Z t :=
    (div_eq_iff hZ.ne').mp (checkerboardRay_logDeriv_eq_sum_deficits e he ht)
  have hh := ((hasDerivAt_id' t).pow 2).mul hd.hasDerivAt
  change HasDerivAt (fun x ↦ x ^ 2 * Z x) (t * Z t * (2 - ∑ i, cbWardDeficit e t i)) t
  convert hh using 1
  norm_num
  linear_combination t * hs

theorem cbWard_head_deficit (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    let d := cbWardDeficit e t
    HasDerivAt (fun x ↦ cbWardHead e x * cbWardDeficit e x i)
      (cbWardDensity e t * ((3 - ∑ j, d j) * d i - d i ^ 2)) t := by
  intro d
  have hp : 0 < 1 + t * e i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (he i))
  have hd : HasDerivAt (fun x ↦ cbWardDeficit e x i) (e i / (1 + t * e i) ^ 2) t := by
    have h := ((hasDerivAt_id' t).mul_const (e i)).const_add 1
    simpa only [cbWardDeficit, checkerboardRayCovariance, one_mul, neg_div, neg_neg] using
      (h.fun_inv hp.ne').const_sub 1
  have hi : t * (e i / (1 + t * e i) ^ 2) = d i - d i ^ 2 := by
    unfold d cbWardDeficit checkerboardRayCovariance
    field_simp
    ring
  convert (cbWard_head_deriv e he ht).mul hd using 1
  change cbWardDensity e t * ((3 - ∑ j, d j) * d i - d i ^ 2) =
    cbWardDensity e t * (2 - ∑ j, d j) * d i + cbWardHead e t * _
  unfold cbWardHead cbWardDensity
  linear_combination -t * checkerboardGaussianRayNormalizer e t * hi

theorem cbWard_head_diag (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (C : I × I → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x ↦ cbWardHead e x * cbWardDiag (cbWardDeficit e x) C)
      (cbWardDensity e t * cbWardGramBoundary (cbWardDeficit e t) C) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (cbWard_head_deficit e he ht i).mul_const (Complex.normSq (C (i, i)))
  simpa only [cbWardGramBoundary, cbWardDiag, Finset.mul_sum, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_assoc] using h

theorem cbWard_head_sum (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    let d := cbWardDeficit e t
    HasDerivAt (fun x ↦ cbWardHead e x * (3 + ∑ i, cbWardDeficit e x i))
      (cbWardDensity e t * (6 - (∑ i, d i) ^ 2 - ∑ i, d i ^ 2)) t := by
  intro d
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ cbWard_head_deficit e he ht i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  convert ((cbWard_head_deriv e he ht).mul_const 3).add h using 1
  · ext x
    simp [mul_add]
  · unfold d
    ring

def cbWardJointCoeff (m : ℕ) (P : ℝ) := 1 + 2 * (1 + (m : ℝ)⁻¹) * P / (1 + P)

def cbWardBoundary (e : I → ℝ) (m : ℕ) (P : ℝ) (C : I × I → ℂ) (t : ℝ) :=
  2 / 3 * (cbWardHead e t * cbWardDiag (cbWardDeficit e t) C) +
    (cbWardGramCoeff m * cbWardSize C * P / (1 + P)) *
      (cbWardHead e t * (3 + ∑ i, cbWardDeficit e t i))

def cbWardSlope (d : I → ℝ) (m : ℕ) (P : ℝ) (C : I × I → ℂ) :=
  2 / 3 * cbWardGramBoundary d C + (cbWardGramCoeff m * cbWardSize C * P / (1 + P)) *
    (6 - (∑ i, d i) ^ 2 - ∑ i, d i ^ 2)

theorem cbWard_boundary_deriv (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (m : ℕ) (P : ℝ)
    (C : I × I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cbWardBoundary e m P C)
      (cbWardDensity e t * cbWardSlope (cbWardDeficit e t) m P C) t := by
  convert ((cbWard_head_diag e he C ht).const_mul (2 / 3)).add
    ((cbWard_head_sum e he ht).const_mul (cbWardGramCoeff m * cbWardSize C * P / (1 + P))) using 1
  · rfl
  · unfold cbWardSlope
    ring

theorem cbWard_boundary_nonneg (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (m : ℕ) {P : ℝ}
    (hp : 0 ≤ P) (C : I × I → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cbWardBoundary e m P C t := by
  have hz : 0 ≤ checkerboardGaussianRayNormalizer e t :=
    Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (he i)))
  have hd (i) := (cbWard_deficit_range e he ht i).1
  have hn : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hm : 0 ≤ cbWardDiag (cbWardDeficit e t) C :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (Complex.normSq_nonneg _)
  have hs : 0 ≤ ∑ i, cbWardDeficit e t i := Finset.sum_nonneg fun i _ ↦ hd i
  unfold cbWardBoundary cbWardHead cbWardGramCoeff
  positivity

/-- The desired constant already suffices on every truncated interval.
The correction is the derivative of a nonnegative function. -/
theorem cbWard_gram_slope (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {m : ℕ} (hm : 0 < m)
    (hr : cbWardMultiplicity e m) (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0) {t : ℝ} (ht : 0 ≤ t) :
    let d := cbWardDeficit e t
    cbWardGram d C ≤ cbWardJointCoeff m P * cbWardSize C - cbWardSlope d m P C := by
  intro d
  have hp : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 0 ≤ cbWardGramCoeff m := by unfold cbWardGramCoeff; positivity
  have hn : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hq : (∑ i, d i ^ 2) ≤ P * (∑ i, d i) ^ 2 := cbWard_deficit_purity e he hs hP ht
  have ha : cbWardJointCoeff m P = 1 + 6 * cbWardGramCoeff m * P / (1 + P) := by
    unfold cbWardJointCoeff cbWardGramCoeff
    ring
  apply (cbWard_gram_bound e he hm hr C hC ht).trans
  rw [ha, cbWardSlope]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hc hn)]

theorem cbWard_density_continuous (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    ContinuousOn (cbWardDensity e) (Ici 0) := by
  intro t ht
  have hp (i) : 0 < 1 + t * e i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mem_Ici.mp ht) (he i))
  have h (i) : ContinuousAt (fun x ↦ (1 + x * e i)⁻¹) t :=
    (show ContinuousAt (fun x ↦ 1 + x * e i) t by fun_prop).inv₀ (hp i).ne'
  apply ContinuousAt.continuousWithinAt
  unfold cbWardDensity checkerboardGaussianRayNormalizer
  fun_prop

theorem cbWard_gram_continuous (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (C : I × I → ℂ) :
    ContinuousOn (fun x ↦ cbWardGram (cbWardDeficit e x) C) (Ici 0) := by
  intro t ht
  have hp (i) : 0 < 1 + t * e i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mem_Ici.mp ht) (he i))
  have h (i) : ContinuousAt (fun x ↦ (1 + x * e i)⁻¹) t :=
    (show ContinuousAt (fun x ↦ 1 + x * e i) t by fun_prop).inv₀ (hp i).ne'
  apply ContinuousAt.continuousWithinAt
  simp only [cbWardGram, cbWardDeficit, checkerboardRayCovariance, sub_sub_cancel,
    Complex.normSq_eq_norm_sq]
  fun_prop

/-- Keep the boundary correction on a finite interval. No asymptotic
assumption on the primitive is needed. -/
theorem cbWard_interval_compare {f g W v : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hW : ∀ t, 0 ≤ t → HasDerivAt W (v t) t)
    (hstart : W 0 = 0) (hend : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hle : ∀ t, 0 ≤ t → f t ≤ g t - v t) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, f t) ≤ ∫ t in (0 : ℝ)..b, g t := by
  have hs : Icc 0 b ⊆ Ici 0 := fun _ h ↦ h.1
  have hfi := (hf.mono hs).integrableOn_Icc (μ := volume)
  have hgi := (hg.mono hs).integrableOn_Icc (μ := volume)
  have hd : ContinuousOn (fun x ↦ -W x) (Icc 0 b) :=
    fun x hx ↦ (hW x hx.1).neg.continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb hd
    (g' := fun x ↦ -v x) (fun x hx ↦ (hW x hx.1.le).neg.hasDerivWithinAt)
    (hfi.sub hgi) (fun x hx ↦ by simp only [Pi.sub_apply]; linarith [hle x hx.1.le])
  rw [intervalIntegral.integral_of_le hb] at h ⊢
  rw [intervalIntegral.integral_of_le hb, ← sub_nonpos,
    ← integral_sub (hfi.mono_set Ioc_subset_Icc_self) (hgi.mono_set Ioc_subset_Icc_self)]
  exact h.trans (by rw [hstart]; simpa using hend b hb)

theorem cbWard_lintegral_compare {f g W v : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (hW : ∀ t, 0 ≤ t → HasDerivAt W (v t) t)
    (hstart : W 0 = 0) (hend : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t ∧ 0 ≤ g t) (hle : ∀ t, 0 ≤ t → f t ≤ g t - v t) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (g t) := by
  have hu : (⋃ n : ℕ, Ioc (0 : ℝ) n) = Ioi 0 := iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ ↦ exists_nat_ge x
  have hd : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) n) :=
    (show Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) n) from
      fun _ _ h ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr h)).directed_le
  rw [← hu, setLIntegral_iUnion_of_directed _ hd, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_mono fun n ↦ ?_
  have hb : 0 ≤ (n : ℝ) := by positivity
  have hs : Icc 0 (n : ℝ) ⊆ Ici 0 := fun _ h ↦ h.1
  have hfi := ((hf.mono hs).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hgi := ((hg.mono hs).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := (n : ℝ)))
  have h := cbWard_interval_compare hf hg hW hstart hend hle hb
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (hm.mono fun t ht ↦ (hn t ht.1.le).1),
      ← ofReal_integral_eq_lintegral_ofReal hgi (hm.mono fun t ht ↦ (hn t ht.1.le).2)]
  exact ENNReal.ofReal_le_ofReal h

theorem cbWard_density_nonneg (e : I → ℝ) (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cbWardDensity e t ∧ 0 ≤ checkerboardGaussianRayNormalizer e t := by
  have hZ : 0 ≤ checkerboardGaussianRayNormalizer e t :=
    Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (he i)))
  exact ⟨mul_nonneg ht hZ, hZ⟩

/-- Integral of the diagonalized Gram expression under t Z(t) dt.
The nonnegative integrals are also meaningful before assuming finite rank tails. -/
theorem cbWard_gram_lintegral (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {P : ℝ} (hP : ∑ i, e i ^ 2 = P) {m : ℕ} (hm : 0 < m)
    (hr : cbWardMultiplicity e m) (C : I × I → ℂ) (hC : (∑ i, C (i, i)) = 0) :
    (∫⁻ t in Ioi 0, ENNReal.ofReal (cbWardDensity e t * cbWardGram (cbWardDeficit e t) C)) ≤
      ENNReal.ofReal (cbWardJointCoeff m P * cbWardSize C) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal (cbWardDensity e t) := by
  have hp : 0 ≤ P := hP ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 0 ≤ cbWardJointCoeff m P * cbWardSize C := by
    have hn : 0 ≤ cbWardSize C := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    unfold cbWardJointCoeff
    positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← ENNReal.ofReal_mul hc]
  have hd := cbWard_density_continuous e he
  refine cbWard_lintegral_compare (hd.mul (cbWard_gram_continuous e he C))
    (continuousOn_const.mul hd) (fun t ht ↦ cbWard_boundary_deriv e he m P C ht)
    (by simp [cbWardBoundary, cbWardHead]) (fun t ht ↦ cbWard_boundary_nonneg e he m hp C ht) ?_ ?_
  · intro t ht
    have h := (cbWard_density_nonneg e he ht).1
    refine ⟨mul_nonneg h (add_nonneg ?_ (Complex.normSq_nonneg _)), mul_nonneg hc h⟩
    have hn (i) := sub_nonneg.mpr (cbWard_deficit_range e he ht i).2
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (hn _) (hn _)) (Complex.normSq_nonneg _)
  · intro t ht
    have h := mul_le_mul_of_nonneg_left (cbWard_gram_slope e he hs hP hm hr C hC ht)
      (cbWard_density_nonneg e he ht).1
    rw [mul_sub, mul_comm (cbWardDensity e t) (cbWardJointCoeff m P * cbWardSize C)] at h
    exact h

end PEPSProofs.ReadoutBorn
