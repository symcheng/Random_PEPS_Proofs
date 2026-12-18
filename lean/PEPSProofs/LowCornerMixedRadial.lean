import PEPSProofs.LowCornerSpectral

/-! Radial integration by parts for the signed low-corner Wick term. -/

open Filter MeasureTheory Set Finset
open scoped BigOperators Topology
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn

/-- Eigenvalues of the normalized marginal. Each covariance eigenvalue occurs
once per Gaussian row, weighted by the reciprocal of the row count. -/
structure MixedSpectrum (I : Type*) [Fintype I] (k : ℕ) where
  v : I → ℝ
  nonneg : ∀ i, 0 ≤ v i
  total : ∑ i, v i = 1

namespace MixedSpectrum

variable {I : Type*} [Fintype I] {k : ℕ} (s : MixedSpectrum I k)

def rate (i : I) := s.v i / k

def eigen (r : Fin k × I) := s.rate r.2

def c := checkerboardRayCovariance s.rate

def Z := checkerboardGaussianRayNormalizer s.eigen

def b := checkerboardRayWhitenedTrace s.rate s.v

def p (t : ℝ) (i : I) := s.c t i * s.v i / s.b t

def m (d : I → ℝ) (t : ℝ) := mixedMean (s.p t) d

def q (d : I → ℝ) (t : ℝ) := mixedSlope (s.p t) (s.c t) d

theorem rate_nonneg (i : I) : 0 ≤ s.rate i := by
  exact div_nonneg (s.nonneg i) (Nat.cast_nonneg _)

theorem c_pos {t : ℝ} (ht : 0 ≤ t) (i : I) : 0 < s.c t i := by
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (s.rate_nonneg i)))

theorem c_le_one {t : ℝ} (ht : 0 ≤ t) (i : I) : s.c t i ≤ 1 := by
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht (s.rate_nonneg i)))

theorem exists_pos : ∃ i, 0 < s.v i := by
  by_contra! h
  have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
  linarith only [hsum, s.total]

theorem b_pos {t : ℝ} (ht : 0 ≤ t) : 0 < s.b t := by
  obtain ⟨i, hi⟩ := s.exists_pos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (s.c_pos ht j).le (s.nonneg j))
    ⟨i, Finset.mem_univ _, mul_pos (s.c_pos ht i) hi⟩

theorem p_nonneg {t : ℝ} (ht : 0 ≤ t) (i : I) : 0 ≤ s.p t i := by
  exact div_nonneg (mul_nonneg (s.c_pos ht i).le (s.nonneg i)) (s.b_pos ht).le

theorem p_total {t : ℝ} (ht : 0 ≤ t) : ∑ i, s.p t i = 1 := by
  unfold p
  rw [← Finset.sum_div]
  exact div_self (s.b_pos ht).ne'

theorem m_mul_b (d : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    s.m d t * s.b t = ∑ i, s.c t i * s.v i * d i := by
  unfold m mixedMean p
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_mul_cancel₀ _ (s.b_pos ht).ne']

theorem m_bound (d : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |s.m d t| ≤ ∑ i, |d i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : s.p t i ≤ 1 := by
    rw [← s.p_total ht]
    exact Finset.single_le_sum (f := s.p t) (fun j _ ↦ s.p_nonneg ht j) (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg (s.p_nonneg ht i)]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem c_deriv {t : ℝ} (ht : 0 ≤ t) (i : I) :
    HasDerivAt (fun x ↦ s.c x i) (-s.rate i * s.c t i ^ 2) t := by
  have h : 0 < 1 + t * s.rate i := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg ht (s.rate_nonneg i))
  simpa only [c, checkerboardRayCovariance, div_eq_mul_inv, inv_pow, one_mul] using
    (((hasDerivAt_id' t).mul_const (s.rate i)).const_add 1).fun_inv h.ne'

theorem c_identity {t : ℝ} (ht : 0 ≤ t) (i : I) :
    t * s.rate i * s.c t i = 1 - s.c t i := by
  have h : 0 < 1 + t * s.rate i := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg ht (s.rate_nonneg i))
  unfold c checkerboardRayCovariance
  linarith only [mul_inv_cancel₀ h.ne']

theorem scaled_c_deriv {t : ℝ} (ht : 0 ≤ t) (i : I) :
    t * (-s.rate i * s.c t i ^ 2) = s.c t i * (s.c t i - 1) := by
  linear_combination -s.c t i * s.c_identity ht i

theorem q_mul_b (d : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    s.q d t * s.b t =
      t * (∑ i, (-s.rate i * s.c t i ^ 2) * s.v i * d i) -
        t * s.m d t * (∑ i, (-s.rate i * s.c t i ^ 2) * s.v i) := by
  let x := s.m d t
  have hq : s.q d t * s.b t = ∑ i, s.c t i * s.v i * (s.c t i * (d i - x)) := by
    change (∑ i, (s.c t i * s.v i / s.b t) * (s.c t i * (d i - x))) * s.b t = _
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_mul_cancel₀ _ (s.b_pos ht).ne']
  have hz : (∑ i, s.c t i * s.v i * (d i - x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← s.m_mul_b d ht]
    change x * s.b t - s.b t * x = 0
    ring
  rw [hq, ← sub_zero (∑ i, s.c t i * s.v i * (s.c t i * (d i - x))), ← hz,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [x]
  linear_combination -s.v i * (d i - s.m d t) * s.scaled_c_deriv ht i

/-- This scaled form of the quotient rule also holds at the left endpoint. -/
theorem m_deriv (d : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m', HasDerivAt (s.m d) m' t ∧ t * m' = s.q d t := by
  let a' (i : I) := (-s.rate i * s.c t i ^ 2) * s.v i
  have hb : HasDerivAt s.b (∑ i, a' i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (s.c_deriv ht i).mul_const (s.v i)
  have hn : HasDerivAt (fun y ↦ ∑ i, s.c y i * s.v i * d i) (∑ i, a' i * d i) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((s.c_deriv ht i).mul_const (s.v i)).mul_const (d i)
  have he : s.m d = fun y ↦ (∑ i, s.c y i * s.v i * d i) / s.b y := by
    funext y
    simp only [m, mixedMean, p, div_mul_eq_mul_div, Finset.sum_div]
  rw [he]
  refine ⟨_, hn.div hb (s.b_pos ht).ne', ?_⟩
  rw [← s.m_mul_b d ht]
  have hq := s.q_mul_b d ht
  unfold a'
  field_simp [(s.b_pos ht).ne']
  simp only [neg_mul] at hq
  linear_combination -hq

theorem Z_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.Z t := by
  exact Finset.prod_nonneg (fun r _ ↦ (s.c_pos ht r.2).le)

theorem Z_deriv [NeZero k] {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt s.Z (-(s.Z t * s.b t)) t := by
  classical
  have hsum : s.b t = ∑ r : Fin k × I, s.c t r.2 * s.rate r.2 := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change s.c t i * s.v i = (k : ℝ) * (s.c t i * (s.v i / k))
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne k)]
  let f (r : Fin k × I) (x : ℝ) := s.c x r.2
  have hd (r : Fin k × I) (_ : r ∈ Finset.univ) :
      HasDerivAt (f r) (-s.rate r.2 * s.c t r.2 ^ 2) t := s.c_deriv ht _
  convert HasDerivAt.fun_finsetProd hd using 1
  · rfl
  rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  change -((∏ j, f j t) * _) = _
  rw [← Finset.prod_erase_mul _ _ hr, smul_eq_mul]
  dsimp only [f]
  ring

theorem trace_center [NeZero k] (d : I → ℝ) (hd : ∑ i, d i = 0) {t : ℝ} (ht : 0 ≤ t) :
    (k : ℝ) * (∑ i, s.c t i * d i) = -(t * s.b t * s.m d t) := by
  rw [mul_assoc, mul_comm (s.b t) (s.m d t), s.m_mul_b d ht]
  have hi (i : I) : (k : ℝ) * (s.c t i * d i) + t * (s.c t i * s.v i * d i) =
      (k : ℝ) * d i := by
    have h := s.c_identity ht i
    unfold rate at h
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne k)] at h
    linear_combination d i * h
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hi i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero] at h
  linarith only [h]

/-- The coefficient of the difference between the raw and centered insertions.
The constant spectral pairing of the two spectator blocks is factored out. -/
def correction (d : I → ℝ) (t : ℝ) (i j : I) :=
  s.c t i * s.c t j * ((1 + s.c t i + s.c t j) * s.m d t + s.q d t -
    t * s.b t * s.m d t)

def primitive (d : I → ℝ) (i j : I) (t : ℝ) :=
  t ^ 3 * s.Z t * s.c t i * s.c t j * s.m d t

theorem primitive_deriv [NeZero k] (d : I → ℝ) (i j : I) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (s.primitive d i j) (t ^ 2 * s.Z t * s.correction d t i j) t := by
  obtain ⟨m', hm, hq⟩ := s.m_deriv d ht
  convert (((((hasDerivAt_id' t).pow 3).mul (s.Z_deriv ht)).mul
    (s.c_deriv ht i)).mul (s.c_deriv ht j)).mul hm using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, correction]
  linear_combination
    -(t ^ 2 * s.Z t * s.c t j * s.m d t) * s.scaled_c_deriv ht i -
    (t ^ 2 * s.Z t * s.c t i * s.m d t) * s.scaled_c_deriv ht j -
    (t ^ 2 * s.Z t * s.c t i * s.c t j) * hq

theorem normalizer_tail (hk : 4 ≤ k) :
    Tendsto (fun t ↦ t ^ 3 * s.Z t) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := s.exists_pos
  have hk₀ : 0 < k := by omega
  have hr : 0 < s.rate i := div_pos hi (by positivity)
  let rows : Fin k ↪ Fin k × I := ⟨fun r ↦ (r, i), fun _ _ h ↦ congrArg Prod.fst h⟩
  let J := Finset.univ.map rows
  have hCard : 4 ≤ J.card := by simpa [J] using hk
  have hJ (r : Fin k × I) (hr : r ∈ J) : s.rate i ≤ s.eigen r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hr
    exact le_rfl
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (s.rate i ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (s.rate i ^ 4)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht _) (s.Z_nonneg ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := checkerboardGaussianRayNormalizer_le_four s.eigen
    (fun r ↦ s.rate_nonneg r.2) J hCard hr hJ ht.le
  calc
    _ ≤ t ^ 3 * ((t * s.rate i) ^ 4)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _)
    _ = _ := by field_simp

theorem primitive_tail (hk : 4 ≤ k) (d : I → ℝ) (i j : I) :
    Tendsto (s.primitive d i j) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ t ^ 3 * s.Z t * ∑ a, |d a|) atTop (𝓝 0) := by
    simpa only [zero_mul] using (s.normalizer_tail hk).mul_const (∑ a, |d a|)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hz := s.Z_nonneg ht
  have hi := (s.c_pos ht i).le
  have hj := (s.c_pos ht j).le
  rw [Function.comp_apply, primitive, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 3 * s.Z t * s.c t i * s.c t j)]
  refine mul_le_mul ?_ (s.m_bound d ht) (abs_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (s.c_le_one ht j)).trans
    (mul_le_of_le_one_right (by positivity) (s.c_le_one ht i))

/-- Aggregate the entrywise correction against any fixed real array. For the
application this is the mean of the pairings of the two spectator blocks. -/
def defect (d : I → ℝ) (L : I → I → ℝ) (t : ℝ) :=
  t ^ 2 * s.Z t * ∑ i, ∑ j, s.correction d t i j * L i j

theorem defect_measurable (d : I → ℝ) (L : I → I → ℝ) : Measurable (s.defect d L) := by
  unfold defect correction m q mixedSlope mixedMean p b c Z checkerboardRayWhitenedTrace
    checkerboardRayCovariance checkerboardGaussianRayNormalizer
  fun_prop

theorem integral_defect_zero (hk : 4 ≤ k) (d : I → ℝ) (L : I → I → ℝ)
    (hi : IntegrableOn (s.defect d L) (Ioi 0)) : (∫ t in Ioi 0, s.defect d L t) = 0 := by
  have : NeZero k := ⟨by omega⟩
  let F (t : ℝ) := ∑ i, ∑ j, s.primitive d i j t * L i j
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt F (s.defect d L t) t := by
    simp only [defect, Finset.mul_sum, ← mul_assoc]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (s.primitive_deriv d i j ht).mul_const (L i j)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h (i j : I) : Tendsto (fun t ↦ s.primitive d i j t * L i j) atTop (𝓝 0) := by
      simpa only [zero_mul] using (s.primitive_tail hk d i j).mul_const (L i j)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ tendsto_finsetSum Finset.univ (fun j _ ↦ h i j))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim]
  simp [F, primitive]

/-- Integrate the centered estimate with the original radial mass. Absolute
integrability of the correction follows from the two integrable endpoints. -/
theorem integral_bound (hk : 4 ≤ k) (d : I → ℝ) (L : I → I → ℝ)
    {f g : ℝ → ℝ} {K : ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t > 0, |f t - s.defect d L t| ≤ K * g t) :
    |∫ t in Ioi 0, f t| ≤ K * ∫ t in Ioi 0, g t := by
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖f t - s.defect d L t‖ ≤ K * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Real.norm_eq_abs _).trans_le (h t ht)
  have hdiff : Integrable (fun t ↦ f t - s.defect d L t) (volume.restrict (Ioi 0)) :=
    (hg.const_mul K).mono' (hf.aestronglyMeasurable.sub
      (s.defect_measurable d L).aestronglyMeasurable) hbound
  have hcorr : IntegrableOn (s.defect d L) (Ioi 0) :=
    (hf.sub hdiff).congr (ae_of_all _ fun t ↦ sub_sub_cancel (f t) _)
  have hle := norm_integral_le_of_norm_le (f := fun t ↦ f t - s.defect d L t)
    (hg.const_mul K) hbound
  rw [integral_sub hf hcorr, s.integral_defect_zero hk d L hcorr, sub_zero, Real.norm_eq_abs,
    integral_const_mul] at hle
  exact hle

end MixedSpectrum

end PEPSProofs.LowCorner
