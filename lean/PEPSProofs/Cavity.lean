module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cavity telescoping identity and its probability bound

These scalar results follow `lem:telescope` and the proof of `thm:A` in the arXiv source.
The prefix contractions and the per-site mean log-error bounds from the Gaussian log-probe
and actual-prefix locality are explicit inputs. The Gaussian model, the locality bound itself
and the cost of the strip-contraction algorithm are outside the statements below.
-/

@[expose] public section

open MeasureTheory

namespace PEPSProofs

/-- `F i` is the normalized contraction before inserting site `i` (zero-based).
`scale` stands for `∏ pₓ · D ^ |E|`, including the uniform case `p ^ N · D ^ |E|`. -/
theorem cavity_telescoping (F : ℕ → ℝ) (scale : ℝ) (N : ℕ) (h_empty : F 0 = 1)
    (h_prefix : ∀ i < N, F i ≠ 0) :
    scale * (∏ i ∈ Finset.range N, F (i + 1) / F i) = scale * F N := by
  congr 1
  apply Finset.prod_range_induction _ _ h_empty N
  intro i hi
  exact (mul_div_cancel₀ _ (h_prefix i hi)).symm

/-- The algebraic bridge used in `fd:lem:logmoments` and `fd:prop:reduction`.
One log cross-ratio is the change in the log insertion ratio when `w` is active. -/
theorem log_cross_ratio {base only_v only_w both : ℝ} (h_base : base ≠ 0)
    (h_v : only_v ≠ 0) (h_w : only_w ≠ 0) (h_both : both ≠ 0) :
    Real.log (both * base / (only_v * only_w)) =
      Real.log (both / only_w) - Real.log (only_v / base) := by
  rw [Real.log_div (mul_ne_zero h_both h_base) (mul_ne_zero h_v h_w),
    Real.log_mul h_both h_base, Real.log_mul h_v h_w,
    Real.log_div h_both h_w, Real.log_div h_v h_base]
  ring

/-- The first telescoping step of `fd:prop:reduction`. At step `i`, `F i` is the
contraction with the first `i` omitted sites restored, and `F_v i` also inserts the target site. -/
theorem log_cross_ratio_telescoping (F F_v : ℕ → ℝ) (n : ℕ)
    (hF : ∀ i ≤ n, F i ≠ 0) (hF_v : ∀ i ≤ n, F_v i ≠ 0) :
    (∑ i ∈ Finset.range n, Real.log (F_v (i + 1) * F i / (F_v i * F (i + 1)))) =
      Real.log (F_v n / F n) - Real.log (F_v 0 / F 0) := by
  calc
    _ = ∑ i ∈ Finset.range n, (Real.log (F_v (i + 1) / F (i + 1)) - Real.log (F_v i / F i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h_lt := Finset.mem_range.mp hi
      exact log_cross_ratio (hF i h_lt.le) (hF_v i h_lt.le)
        (hF _ h_lt) (hF_v _ h_lt)
    _ = _ := Finset.sum_range_sub (fun i => Real.log (F_v i / F i)) n

private theorem relative_error_of_log_error {Z approx ε : ℝ} (hZ : 0 < Z)
    (h_approx : 0 < approx) (hε : 0 < ε)
    (h_log : |Real.log approx - Real.log Z| ≤ Real.log (1 + ε)) :
    |approx - Z| ≤ ε * Z := by
  have h_scale : 0 < 1 + ε := by linarith
  have h_ratio : 0 < approx / Z := div_pos h_approx hZ
  rw [← Real.log_div h_approx.ne' hZ.ne'] at h_log
  obtain ⟨h_lower_log, h_upper_log⟩ := abs_le.mp h_log
  have h_upper := (Real.log_le_log_iff h_ratio h_scale).mp h_upper_log
  have h_inverse : (1 + ε)⁻¹ ≤ approx / Z := by
    apply (Real.log_le_log_iff (inv_pos.mpr h_scale) h_ratio).mp
    simpa only [Real.log_inv] using h_lower_log
  have h_lower : 1 - ε ≤ approx / Z := calc
    1 - ε ≤ 1 / (1 + ε) := (le_div_iff₀ h_scale).mpr (by nlinarith [sq_nonneg ε])
    _ ≤ approx / Z := by simpa only [one_div] using h_inverse
  rw [abs_le]
  constructor
  · have h := (le_div_iff₀ hZ).mp h_lower
    nlinarith only [h]
  · have h := (div_le_iff₀ hZ).mp h_upper
    nlinarith only [h]

/-- Probability guarantee in the cavity algorithm. The two products are the exact and
truncated partition functions with the same positive scale. `budget i` bounds the mean
absolute log-error at site `i`. Positivity holds almost surely, and the ratios may be dependent. -/
theorem cavity_product_relative_error {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sites : Finset ι)
    (R R_trunc : ι → Ω → ℝ) (scale ε η : ℝ) (budget : ι → ℝ)
    (h_scale : 0 < scale) (hε : 0 < ε)
    (h_pos : ∀ᵐ ω ∂μ, ∀ i ∈ sites, 0 < R i ω ∧ 0 < R_trunc i ω)
    (h_int : ∀ i ∈ sites, Integrable (fun ω => |Real.log (R_trunc i ω) - Real.log (R i ω)|) μ)
    (h_mean : ∀ i ∈ sites, (∫ ω, |Real.log (R_trunc i ω) - Real.log (R i ω)| ∂μ) ≤ budget i)
    (h_budget : (∑ i ∈ sites, budget i) ≤ η * Real.log (1 + ε)) :
    μ.real {ω | |scale * (∏ i ∈ sites, R_trunc i ω) - scale * (∏ i ∈ sites, R i ω)| >
      ε * (scale * (∏ i ∈ sites, R i ω))} ≤ η := by
  let Z (ω : Ω) := scale * (∏ i ∈ sites, R i ω)
  let Z_trunc (ω : Ω) := scale * (∏ i ∈ sites, R_trunc i ω)
  let err (i : ι) (ω : Ω) := |Real.log (R_trunc i ω) - Real.log (R i ω)|
  let total (ω : Ω) := ∑ i ∈ sites, err i ω
  let threshold := Real.log (1 + ε)
  let bad : Set Ω := {ω | |Z_trunc ω - Z ω| > ε * Z ω}
  let large : Set Ω := {ω | threshold ≤ total ω}
  change μ.real bad ≤ η
  have h_threshold : 0 < threshold := Real.log_pos (by linarith)
  have h_inclusion : ∀ᵐ ω ∂μ, ω ∈ bad → ω ∈ large := by
    filter_upwards [h_pos] with ω hω hbad
    have h_product : 0 < ∏ i ∈ sites, R i ω := Finset.prod_pos fun i hi => (hω i hi).1
    have h_product_trunc : 0 < ∏ i ∈ sites, R_trunc i ω :=
      Finset.prod_pos fun i hi => (hω i hi).2
    have h_log_sum : Real.log (Z_trunc ω) - Real.log (Z ω) =
        ∑ i ∈ sites, (Real.log (R_trunc i ω) - Real.log (R i ω)) := by
      dsimp only [Z, Z_trunc]
      rw [Real.log_mul h_scale.ne' h_product_trunc.ne',
        Real.log_mul h_scale.ne' h_product.ne',
        Real.log_prod (fun i hi => (hω i hi).2.ne'),
        Real.log_prod (fun i hi => (hω i hi).1.ne'), Finset.sum_sub_distrib]
      ring
    have h_log_le : |Real.log (Z_trunc ω) - Real.log (Z ω)| ≤ total ω := by
      rw [h_log_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    by_contra hlarge
    have h_small : total ω ≤ threshold := le_of_lt (lt_of_not_ge hlarge)
    exact (not_lt_of_ge (relative_error_of_log_error (mul_pos h_scale h_product)
      (mul_pos h_scale h_product_trunc) hε (h_log_le.trans h_small))) hbad
  have h_total : Integrable total μ := integrable_finsetSum sites h_int
  have h_nonneg : 0 ≤ᵐ[μ] total := ae_of_all μ fun ω =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have h_tail : threshold * μ.real large ≤ η * threshold := calc
    _ ≤ ∫ ω, total ω ∂μ := mul_meas_ge_le_integral_of_nonneg h_nonneg h_total threshold
    _ = ∑ i ∈ sites, ∫ ω, err i ω ∂μ := integral_finsetSum sites h_int
    _ ≤ ∑ i ∈ sites, budget i := Finset.sum_le_sum h_mean
    _ ≤ η * threshold := h_budget
  calc
    μ.real bad ≤ μ.real large :=
      ENNReal.toReal_mono (measure_ne_top μ large) (measure_mono_ae h_inclusion)
    _ ≤ η := (mul_le_mul_iff_right₀ h_threshold).mp (h_tail.trans_eq (mul_comm η threshold))

/-- The envelope in the proof of `thm:A`, with the paper's constant `C_β`. -/
theorem cavity_radius_envelope {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    (4 * r + 4) * Real.exp (-β * r) ≤ (4 + 8 / (Real.exp 1 * β)) * Real.exp (-β * r / 2) := by
  have h_decay : Real.exp (-β * r / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ.le hr])
  have h_linear : 4 * r * Real.exp (-β * r / 2) ≤ 8 / (Real.exp 1 * β) := calc
    _ = β * r / 2 * Real.exp (-(β * r / 2)) * (8 / β) := by
      rw [show -β * r / 2 = -(β * r / 2) by ring]
      field_simp
      ring
    _ ≤ Real.exp (-1) * (8 / β) := by
      exact mul_le_mul_of_nonneg_right (Real.mul_exp_neg_le_exp_neg_one (β * r / 2)) (by positivity)
    _ = _ := by
      rw [Real.exp_neg]
      field_simp
  have h_polynomial : (4 * r + 4) * Real.exp (-β * r / 2) ≤ 4 + 8 / (Real.exp 1 * β) := calc
    _ = 4 * r * Real.exp (-β * r / 2) + 4 * Real.exp (-β * r / 2) := by ring
    _ ≤ 8 / (Real.exp 1 * β) + 4 := add_le_add h_linear (by linarith only [h_decay])
    _ = _ := add_comm _ _
  have h_split : Real.exp (-β * r) = Real.exp (-β * r / 2) * Real.exp (-β * r / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h_polynomial (Real.exp_pos _).le

/-- Any radius above the real logarithmic threshold satisfies the error budget in `thm:A`.
For the paper's choice, `A` is the envelope prefactor and `B = η log(1 + ε)`. -/
theorem cavity_radius_budget {A B β r : ℝ} (hA : 0 < A) (hB : 0 < B) (hβ : 0 < β)
    (hr : 2 / β * Real.log (A / B) ≤ r) : A * Real.exp (-β * r / 2) ≤ B := by
  have h_scaled := mul_le_mul_of_nonneg_left hr (show 0 ≤ β / 2 by positivity)
  have h_cancel : β / 2 * (2 / β * Real.log (A / B)) = Real.log (A / B) := by
    field_simp
  rw [h_cancel, Real.log_div hA.ne' hB.ne'] at h_scaled
  have h_exponent : -β * r / 2 ≤ Real.log (B / A) := by
    rw [Real.log_div hB.ne' hA.ne']
    nlinarith only [h_scaled]
  calc
    A * Real.exp (-β * r / 2) ≤ A * Real.exp (Real.log (B / A)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exponent) hA.le
    _ = B := by rw [Real.exp_log (div_pos hB hA), mul_div_cancel₀ _ hA.ne']

/-- The probability conclusion of `thm:A` at any radius above the paper's threshold.
The site bound is what the log-probe and locality supply in the paper, with
`K = (p / (p - 1)) · C`. A natural radius can be substituted for `r`. -/
theorem cavity_product_relative_error_at_radius {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sites : Finset ι) (h_sites : sites.Nonempty)
    (R R_trunc : ι → Ω → ℝ) (scale ε η K β r : ℝ)
    (h_scale : 0 < scale) (hε : 0 < ε) (hη : 0 < η) (hK : 0 < K) (hβ : 0 < β) (hr : 0 ≤ r)
    (h_radius : 2 / β * Real.log ((sites.card * K * (4 + 8 / (Real.exp 1 * β))) /
      (η * Real.log (1 + ε))) ≤ r)
    (h_pos : ∀ᵐ ω ∂μ, ∀ i ∈ sites, 0 < R i ω ∧ 0 < R_trunc i ω)
    (h_int : ∀ i ∈ sites, Integrable (fun ω => |Real.log (R_trunc i ω) - Real.log (R i ω)|) μ)
    (h_mean : ∀ i ∈ sites, (∫ ω, |Real.log (R_trunc i ω) - Real.log (R i ω)| ∂μ) ≤
      K * ((4 * r + 4) * Real.exp (-β * r))) :
    μ.real {ω | |scale * (∏ i ∈ sites, R_trunc i ω) - scale * (∏ i ∈ sites, R i ω)| >
      ε * (scale * (∏ i ∈ sites, R i ω))} ≤ η := by
  have h_card : 0 < (sites.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h_sites
  have h_prefactor : 0 < (sites.card : ℝ) * K * (4 + 8 / (Real.exp 1 * β)) := by positivity
  have h_threshold : 0 < η * Real.log (1 + ε) := mul_pos hη (Real.log_pos (by linarith))
  have h_tail := cavity_radius_budget h_prefactor h_threshold hβ h_radius
  apply cavity_product_relative_error μ sites R R_trunc scale ε η _ h_scale hε h_pos h_int h_mean
  calc
    _ = (sites.card : ℝ) * K * ((4 * r + 4) * Real.exp (-β * r)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    _ ≤ (sites.card : ℝ) * K * ((4 + 8 / (Real.exp 1 * β)) * Real.exp (-β * r / 2)) :=
      mul_le_mul_of_nonneg_left (cavity_radius_envelope hβ hr) (by positivity)
    _ = (sites.card : ℝ) * K * (4 + 8 / (Real.exp 1 * β)) * Real.exp (-β * r / 2) := by ring
    _ ≤ _ := h_tail

end PEPSProofs
