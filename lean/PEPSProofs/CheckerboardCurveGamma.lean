import PEPSProofs.CheckerboardCurveSeries
import PEPSProofs.CheckerboardWardGaussian
import PEPSProofs.CheckerboardWardInverse

/-! Integration of the reference tilt in the measured singleton bound.
The shape parameter is real and the order of the moment is a natural number. -/

open MeasureTheory Finset
noncomputable section

namespace PEPSProofs.ReadoutBorn

def cbCurveProd (k : ℝ) (n : ℕ) :=
  ∏ i ∈ range n, (k - ((i : ℝ) + 1))⁻¹

theorem cbCurve_base {k : ℝ} (hk : 1 < k) :
    (∫ x : ℝ in Set.Ioi 0, (x + 1) ^ (-k)) = (k - 1)⁻¹ := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (fun x : ℝ ↦ x ^ (-k)) (Set.Ioi 1)
  have hs : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
    ext x
    simp
  rw [hs, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow] at h
  rw [h, show -k + 1 = -(k - 1) by ring, neg_div_neg_eq, one_div]

theorem cbCurve_step (n : ℕ) {k : ℝ} (hk : (n : ℝ) + 2 < k) :
    n.factorial * cbCurveProd (k - 1) (n + 1) - n.factorial * cbCurveProd k (n + 1) =
      (n + 1).factorial * cbCurveProd k (n + 2) := by
  have hs : cbCurveProd k (n + 1) = cbCurveProd (k - 1) n * (k - 1)⁻¹ := by
    unfold cbCurveProd
    rw [prod_range_succ']
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1
    exact prod_congr rfl fun i _ ↦ by ring_nf
  have hc (x : ℝ) (m : ℕ) : cbCurveProd x (m + 1) =
      cbCurveProd x m * (x - ((m : ℝ) + 1))⁻¹ := prod_range_succ _ _
  rw [hc k (n+1), hc (k-1) n, hs, Nat.factorial_succ]
  push_cast
  rw [show k - 1 - (↑n + 1) = k - (↑n + 1 + 1) by ring]
  have ha : 0 < k - (↑n + 1 + 1) := by linarith
  have hb : 0 < k - 1 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  field_simp
  ring

theorem cbCurve_reference (n : ℕ) {k : ℝ} (hk : (n : ℝ) + 1 < k) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (x + 1) ^ (-k)) (Set.Ioi 0) ∧
    (∫ x : ℝ in Set.Ioi 0, x ^ n * (x + 1) ^ (-k)) =
      n.factorial * cbCurveProd k (n + 1) := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hk
    simp only [pow_zero, one_mul]
    refine ⟨integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num), ?_⟩
    simp [cbCurve_base hk, cbCurveProd]
  | succ n ih =>
    push_cast at hk
    obtain ⟨h₁, e₁⟩ := ih (k := k - 1) (by linarith)
    obtain ⟨h₂, e₂⟩ := ih (k := k) (by linarith)
    have he (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
        x ^ (n + 1) * (x + 1) ^ (-k) =
        x ^ n * (x + 1) ^ (-(k - 1)) - x ^ n * (x + 1) ^ (-k) := by
      rw [show -(k - 1) = -k + 1 by ring, Real.rpow_add (by linarith [Set.mem_Ioi.mp hx] : 0 < x + 1),
        Real.rpow_one, pow_succ]
      ring
    refine ⟨(h₁.sub h₂).congr_fun (fun x hx ↦ (he x hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_sub h₁ h₂, e₁, e₂]
    exact cbCurve_step n (by linarith)

theorem cbCurve_rescale (n : ℕ) {q k : ℝ} (hk : k = (q / 12)⁻¹) (hq : 0 < q) :
    cbCurveInverse n q = k ^ n * cbCurveProd k n := by
  have hk0 : 0 < k := hk.symm ▸ inv_pos.mpr (by positivity)
  have hkq : q / 12 = k⁻¹ := by rw [hk, inv_inv]
  unfold cbCurveInverse cbCurveProd
  rw [← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [show 1 - ((i : ℝ) + 1) / 12 * q = (k - (↑i + 1)) / k by
    rw [show ((i : ℝ) + 1) / 12 * q = (↑i + 1) * (q / 12) by ring, hkq]
    field_simp, inv_div, div_eq_mul_inv]

theorem cbCurve_scaled (n : ℕ) {q k : ℝ} (hk : k = (q / 12)⁻¹) (hq : 0 < q)
    (hn : (n : ℝ) + 1 < k) :
    IntegrableOn (fun t : ℝ ↦ (t / 12) ^ n * (1 + t / k) ^ (-k)) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, (t / 12) ^ n * (1 + t / k) ^ (-k)) =
      n.factorial / 12 ^ n * cbCurveInverse (n + 1) q := by
  have hk0 : 0 < k := by rw [hk]; positivity
  let f (x : ℝ) := x ^ n * (x + 1) ^ (-k)
  have h (t : ℝ) : (t / 12) ^ n * (1 + t / k) ^ (-k) = (k / 12) ^ n * f (k⁻¹ * t) := by
    unfold f
    rw [← mul_assoc, ← mul_pow, show k / 12 * (k⁻¹ * t) = t / 12 by field_simp,
      div_eq_inv_mul t k, add_comm (1 : ℝ)]
  have hI : (∫ t : ℝ in Set.Ioi 0, (t / 12) ^ n * (1 + t / k) ^ (-k)) =
      n.factorial / 12 ^ n * cbCurveInverse (n + 1) q := by
    simp_rw [h]
    rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hk0), mul_zero,
      inv_inv, smul_eq_mul, cbCurve_rescale _ hk hq]
    unfold f
    rw [(cbCurve_reference n hn).2, div_pow, pow_succ]
    ring
  refine ⟨?_, hI⟩
  by_contra hni
  rw [integral_undef hni, cbCurve_rescale _ hk hq] at hI
  have hp : 0 < cbCurveProd k (n + 1) := by
    apply prod_pos
    intro i hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    exact inv_pos.mpr (by linarith)
  have hf := Nat.factorial_pos n
  exact (ne_of_lt (by positivity : (0 : ℝ) < n.factorial / 12 ^ n *
    (k ^ (n + 1) * cbCurveProd k (n + 1)))) hI

structure CbCurveIntegral (f : ℝ → ℝ) (a : ℝ) : Prop where
  integrable : IntegrableOn f (Set.Ioi 0)
  bound : (∫ t : ℝ in Set.Ioi 0, f t) ≤ a

variable {I : Type*} [Fintype I] {e : I → ℝ}

theorem cbCurve_normalizer_nonneg (he : ∀ i, 0 ≤ e i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ checkerboardGaussianRayNormalizer e t :=
  prod_nonneg fun i _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (he i)))

theorem cbCurve_gamma (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    {q : ℝ} (hc : ∑ i, e i ^ 2 = q / 12) (hq : q ≤ 1) {n : ℕ} (hn : n ≤ 6) :
    CbCurveIntegral (fun t ↦ (t / 12) ^ n * checkerboardGaussianRayNormalizer e t)
      (n.factorial / 12 ^ n * cbCurveInverse (n + 1) q) := by
  have hp := (cbWard_purity_pos e hs hc).2
  have hk : (n : ℝ) + 1 < (q / 12)⁻¹ := by
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    rw [← one_div, lt_div_iff₀ hp]
    nlinarith
  obtain ⟨hi, hi'⟩ := cbCurve_scaled n rfl (by linarith : 0 < q) hk
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      (t / 12) ^ n * checkerboardGaussianRayNormalizer e t ≤
        (t / 12) ^ n * (1 + t / (q / 12)⁻¹) ^ (-(q / 12)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (Set.mem_Ioi.mp ht).le
    exact mul_le_mul_of_nonneg_left (cbWard_normalizer e he hs hc hp ht') (by positivity)
  have hi₀ : IntegrableOn (fun t ↦ (t / 12) ^ n * checkerboardGaussianRayNormalizer e t)
      (Set.Ioi 0) := by
    apply hi.mono' (by unfold checkerboardGaussianRayNormalizer; fun_prop)
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioi] with t hl ht
    have ht' := (Set.mem_Ioi.mp ht).le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cbCurve_normalizer_nonneg he ht'))]
    exact hl
  exact ⟨hi₀, (integral_mono_ae hi₀ hi hle).trans_eq hi'⟩

end PEPSProofs.ReadoutBorn
