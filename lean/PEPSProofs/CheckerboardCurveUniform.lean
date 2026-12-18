import PEPSProofs.CheckerboardCurveBoundary
import PEPSProofs.CheckerboardCurveReference
import PEPSProofs.CheckerboardCurvatureCertificate

/-! The uniform price for the ordinary rows of fd:eq:checker6emptysite. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {k n : ℕ} {v : I → ℝ}

theorem cbCurve_Rk_bound {r P : ℝ} (hr : 3 ≤ r) (hp : P ∈ Set.Icc (0 : ℝ) 1) :
    cbCurveRk r P ≤ 1 + 2 / r := by
  have h₀ : 0 < r := by linarith
  have ha : 0 ≤ 1 - 1 / r ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  have hb : 1 - 1 / r ^ 2 ≤ 1 - P ^ 2 / r ^ 2 :=
    sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_one₀ hp.1 hp.2) (sq_nonneg r)) _
  have hc : 0 < 1 - P ^ 2 / r ^ 2 := lt_of_lt_of_le
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))) hb
  apply (div_le_iff₀ hc).mpr
  rw [mul_comm (1 + 2 / r)]
  have := hp.1
  exact mul_le_mul hb (by gcongr; linarith [hp.2]) (by positivity) (by positivity)

theorem cbCurve_uniform_tilt [DecidableEq I] (hk : 4 < k)
    {S D : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1)
    (hD : D.IsHermitian) (hd : D.trace = 0) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    let c := checkerboardRayCovariance v a
    let M := checkerboardWhitenedInput c S
    let X := checkerboardWhitenedInput c D
    (∫ g, cbCurveRows M X g ∂law (Fin k × I)) ≤
      (1 + a) * (1 + 2 / (k : ℝ)) * (1 + a / 2) * ‖D‖ ^ 2 := by
  intro c M X
  let σ := cbCurveNormalized M
  obtain ⟨hb, hv', hσ, ht', _⟩ := cbCurve_normalized hv ha hS hs
  have hr : M.trace.re⁻¹ ≤ 1 + a := by
    refine hv'.trans (add_le_add_right (mul_le_of_le_one_right ha ?_) _)
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by
      rw [one_pow]
      exact (mul_le_of_le_one_left (cbCurve_probability hv ht).2.1
        (FrontierHaar.frobenius_sq_le_one_of_density _ hS hs)).trans (cbCurve_probability hv ht).2.2⟩
  have h₁ : ∑ i, hσ.isHermitian.eigenvalues i = 1 := by
    simpa [ht', Complex.re_sum] using (congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hk₃ : 3 ≤ k := by omega
  have he := hσ.eigenvalues_nonneg
  have hp := (cbCurve_radial hk₃ he h₁ rfl).bound.trans
    (cbCurve_Rk_bound (by exact_mod_cast hk₃) (cbCurve_probability he h₁).2)
  have hl := (cbCurve_normalized_rows hk (cbCurve_trace_one hk) hS hs hD hd hv ht ha hσ).2
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_mul (mul_le_mul hr hp (cbCurve_radial_nonneg hk₃ he) (by positivity))
    (add_le_add_right (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha
      (FrontierHaar.frobenius_sq_le_one_of_density _ hσ ht')) (by norm_num)) _)
    (by positivity) (by positivity)

theorem cbCurve_row_z_bound (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cbCurveRowZ n v t ≤ (1 + t / n) ^ (-(n : ℝ)) := by
  let a : ℝ := t / n
  have ha : 0 ≤ a := by unfold a; positivity
  have h (s : Finset I) : 1 + a * (∑ i ∈ s, v i) ≤ ∏ i ∈ s, (1 + a * v i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (mul_nonneg ha (hv i))))
      linear_combination mul_nonneg (mul_nonneg (sq_nonneg a) (hv i)) (sum_nonneg (s := s) fun j _ ↦ hv j)
  have he := h univ
  rw [hs, mul_one] at he
  have hp : 0 < 1 + a := by positivity
  rw [cbCurveRowZ, checkerboardGaussianRayNormalizer, Fintype.prod_prod_type,
    Real.rpow_neg (show 0 ≤ 1 + t / n by positivity), Real.rpow_natCast]
  simp only [cbCurveRepeat, show ∀ i, t * (v i / n) = a * v i by intro i; unfold a; ring,
    prod_inv_distrib, prod_const, card_univ, Fintype.card_fin]
  exact inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le he _)

def cbCurveEnvelope (r t : ℝ) :=
  ((r⁻¹ * t + 1) ^ (-(r - 1))) * (1 + (r⁻¹ * t) / 2)

theorem cbCurve_envelope_integral {r : ℝ} (hr : 3 < r) :
    CbCurveIntegral (cbCurveEnvelope r) (r / (r - 2) * (1 + 1 / (2 * (r - 3)))) := by
  have hp : 0 < r := by linarith
  have hp' : 0 < r - 2 := by linarith
  have hp'' : 0 < r - 3 := by linarith
  let f (x : ℝ) := (x + 1) ^ (-(r - 1))
  obtain ⟨h₀, e₀⟩ := cbCurve_reference 0 (by push_cast; linarith : (↑(0 : ℕ) : ℝ) + 1 < r - 1)
  obtain ⟨h₁, e₁⟩ := cbCurve_reference 1 (by push_cast; linarith : (↑(1 : ℕ) : ℝ) + 1 < r - 1)
  norm_num [cbCurveProd, prod_range_succ, Nat.factorial, show r - 1 - 1 = r - 2 by ring,
    show r - 1 - 2 = r - 3 by ring] at h₀ e₀ h₁ e₁
  have he : (∫ t in Set.Ioi 0, cbCurveEnvelope r t) =
      r / (r - 2) * (1 + 1 / (2 * (r - 3))) := by
    have h : cbCurveEnvelope r =
        fun t ↦ (fun x ↦ f x + 1 / 2 * (x * f x)) (r⁻¹ * t) := by
      funext t
      unfold cbCurveEnvelope f
      ring
    rw [h, integral_comp_mul_left_Ioi _ 0 (inv_pos.mpr hp), mul_zero, inv_inv, smul_eq_mul]
    unfold f
    rw [neg_sub, integral_add h₀ (h₁.const_mul _), integral_const_mul, e₀, e₁]
    field_simp
  refine ⟨?_, he.le⟩
  by_contra hi
  rw [integral_undef hi] at he
  exact (ne_of_gt (by positivity)) he.symm

open CheckerboardStar

theorem cbCurve_uniform_price (hn : 3 < n) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    CbCurveIntegral (fun t ↦ cbCurveEnvelope n t * (1 + 2 / (k : ℝ)) * q)
      ((unconditionedPrice k n : ℝ) * q) := by
  obtain ⟨hi, he⟩ := cbCurve_envelope_integral (show 3 < (n : ℝ) by exact_mod_cast hn)
  refine ⟨(hi.mul_const _).mul_const _, ?_⟩
  rw [integral_mul_const, integral_mul_const]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1 + 2 / (k : ℝ) by positivity)).trans_eq ?_) hq
  unfold unconditionedPrice
  push_cast [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub hn.le]
  ring

theorem cbCurve_uniform_density [DecidableEq I] (hk : 4 < k)
    {S D : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1)
    (hD : D.IsHermitian) (hd : D.trace = 0) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    {t : ℝ} (ht' : 0 ≤ t) :
    cbCurveRowZ n v t * (∫ g, cbCurveRows (cbCurveTilted n v t S) (cbCurveTilted n v t D) g
      ∂law (Fin k × I)) ≤ cbCurveEnvelope n t * (1 + 2 / (k : ℝ)) * ‖D‖ ^ 2 := by
  have he := cbCurve_uniform_tilt hk hS hs hD hd hv ht (show 0 ≤ t / n by positivity)
  have hz := cbCurve_row_z_bound (n := n) hv ht ht'
  refine ((mul_le_mul_of_nonneg_left he (cbCurve_row_z_nonneg hv ht')).trans
    (mul_le_mul_of_nonneg_right hz (by positivity))).trans_eq ?_
  unfold cbCurveEnvelope
  rw [← div_eq_inv_mul, add_comm (t / (n : ℝ)), neg_sub, sub_eq_add_neg,
    Real.rpow_add (by positivity : 0 < 1 + t / n), Real.rpow_one]
  ring

end PEPSProofs.ReadoutBorn
