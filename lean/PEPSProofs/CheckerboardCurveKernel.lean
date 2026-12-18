import PEPSProofs.CheckerboardWardMixing

/-! Interpolating the two actual endpoint traces in fd:eq:checker6spectral.
The integral identity uses a cubic denominator. It requires no separation
of the endpoint traces and no lower bound on either eigenvalue. -/

open MeasureTheory
noncomputable section

namespace PEPSProofs.ReadoutBorn

def cbCurveKernel (a b s : ℝ) := 2 * (1 - s) * a * b ^ 2 / (s * a + (1 - s) * b) ^ 3

theorem cbCurve_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ cbCurveKernel a b s) ∧
    IntervalIntegrable (cbCurveKernel a b) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, cbCurveKernel a b s) = 1 := by
  have hc : ContinuousOn (cbCurveKernel a b) (Set.uIcc (0 : ℝ) 1) := by
    unfold cbCurveKernel
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun s hs ↦ pow_ne_zero 3 (cbWard_line_pos ha hb hs).ne')
  have hi : IntervalIntegrable (cbCurveKernel a b) volume 0 1 := hc.intervalIntegrable
  let F (s : ℝ) := -(((1 - s) * b / (s * a + (1 - s) * b)) ^ 2)
  have hd (s) (hs : s ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (cbCurveKernel a b s) s := by
    have h₁ : HasDerivAt (fun x : ℝ ↦ x * a) (1 * a) s :=
      (hasDerivAt_id' s).mul_const a
    have h₂ := ((hasDerivAt_id' s).const_sub 1).mul_const b
    have hr := cbWard_line_pos ha hb hs
    convert ((h₂.div (h₁.add h₂) hr.ne').pow 2).neg using 1
    norm_num [Pi.div_apply, Pi.add_apply, cbCurveKernel]
    field_simp
    ring
  refine ⟨?_, hi, ?_⟩
  · intro s hs
    have h := sub_nonneg.mpr hs.2
    have hs' := hs.1
    unfold cbCurveKernel
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F, hb.ne']

theorem cbCurve_integrate {L : ℝ → ℝ} {C : ℝ} (hi : IntervalIntegrable L volume 0 1)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, L s ≤ 2 * (1 - s) * C) :
    (∫ s in (0 : ℝ)..1, L s) ≤ C := by
  have hc : Continuous (fun s : ℝ ↦ 2 * (1 - s) * C) := by fun_prop
  refine (intervalIntegral.integral_mono_on zero_le_one hi (hc.intervalIntegrable _ _) h).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (g := fun x : ℝ ↦ x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} [SFinite μ]

theorem cbCurve_mixing {w a b : J → Ω → ℝ} {C : ℝ} (hw : ∀ j, Integrable (w j) μ)
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hpos : ∀ j, ∀ᵐ z ∂μ, 0 < a j z ∧ 0 < b j z)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cbWardMass μ (fun j z ↦ cbCurveKernel (a j z) (b j z) s * w j z) ≤ 2 * (1 - s) * C) :
    cbWardMass μ w ≤ C := by
  let F (j : J) (s : ℝ) := ∫ z, cbCurveKernel (a j z) (b j z) s * w j z ∂μ
  have hf (j : J) : IntervalIntegrable (F j) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, F j s) = ∫ z, w j z ∂μ := by
    refine cbWard_unit_kernel (hw j) (fun z ↦ cbCurveKernel (a j z) (b j z)) ?_ ?_
    · unfold Function.uncurry cbCurveKernel
      fun_prop
    exact (hpos j).mono fun _ hz ↦ cbCurve_kernel hz.1 hz.2
  have hi (j : J) (_ : j ∈ Finset.univ) := (hf j).1
  have he : (∫ s in (0 : ℝ)..1, ∑ j, F j s) = cbWardMass μ w :=
    (intervalIntegral.integral_finsetSum hi).trans (Finset.sum_congr rfl fun j _ ↦ (hf j).2)
  rw [← he]
  apply cbCurve_integrate _ h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (integrable_finsetSum _ fun j hj ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hi j hj))

theorem cbCurve_center {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s w z : ℝ) (r : ℂ) (m y : J → ℂ) :
    cbCurveKernel a b s *
        (w / (a * z) * ∑ j, Complex.normSq (m j - r * ((b : ℂ)⁻¹ * y j))) =
      2 * (1 - s) * (w / (z * (s * a + (1 - s) * b) ^ 3) *
        ∑ j, Complex.normSq ((b : ℂ) * m j - r * y j)) := by
  have he (j : J) : Complex.normSq ((b : ℂ) * m j - r * y j) =
      b ^ 2 * Complex.normSq (m j - r * ((b : ℂ)⁻¹ * y j)) := by
    have hn : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [show (b : ℂ) * m j - r * y j = b * (m j - r * ((b : ℂ)⁻¹ * y j)) by field_simp,
      Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  simp_rw [he]
  rw [← Finset.mul_sum]
  unfold cbCurveKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

end PEPSProofs.ReadoutBorn
