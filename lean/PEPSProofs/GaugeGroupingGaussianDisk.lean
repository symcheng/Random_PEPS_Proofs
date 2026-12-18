import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.Norm

/-! Uniform Gaussian mass for the entry neighborhoods in a good rectangle. -/

open MeasureTheory ProbabilityTheory Set

namespace PEPSProofs.GaugeGrouping

def pairComplex (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

private theorem gaussianPairPDF (x : ℝ × ℝ) :
    gaussianPDF 0 1 x.1 * gaussianPDF 0 1 x.2 =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖pairComplex x‖ ^ 2) / 2)) := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.sq_norm,
    Complex.normSq_apply, pairComplex]
  rw [show -(x.1 * x.1 + x.2 * x.2) / 2 = -x.1 ^ 2 / 2 + -x.2 ^ 2 / 2 by ring,
    Real.exp_add]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi]
  rw [← hc]
  ring

private theorem norm_pair_complex_sub_le (c : ℂ) (x : ℝ × ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hx : x ∈ Icc (c.re - u) (c.re + u) ×ˢ Icc (c.im - u) (c.im + u)) :
    ‖pairComplex x - c‖ ≤ √2 * u := by
  have hre : |x.1 - c.re| ≤ u := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have him : |x.2 - c.im| ≤ u := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hsre := pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hsim := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs] at hsre hsim
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [Complex.sub_re, Complex.sub_im, pairComplex]
  nlinarith [hsre, hsim]

private theorem gaussianDisk_numerical :
    (1 : ℝ) / 100 ≤ 4 * ((2 * Real.pi)⁻¹ * Real.exp (-4)) := by
  have hexp : Real.exp 4 ≤ 55 := by
    have heq : Real.exp 4 = Real.exp 1 ^ 4 := by
      simp [← Real.exp_nat_mul]
    rw [heq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num : 2.7182818286 ≤ (2.72 : ℝ))) 4).trans (by norm_num)
  rw [Real.exp_neg]
  have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hp := Real.pi_pos
  have he := Real.exp_pos 4
  calc
    (1 : ℝ) / 100 ≤ 4 / ((2 * Real.pi) * Real.exp 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hh := mul_le_mul hpi hexp he.le (by norm_num : (0 : ℝ) ≤ 3.15)
      nlinarith
    _ = 4 * ((2 * Real.pi)⁻¹ * (Real.exp 4)⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv]

/-- A unit-variance circular Gaussian, represented by two independent real standard
Gaussian samples divided by `√2`, hits any disk of radius `u ≤ 1` centered in the unit disk
with probability at least `u²/100`. -/
theorem gaussianPair_disk_mass (a : ℂ) (ha : ‖a‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    ENNReal.ofReal (u ^ 2 / 100) ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {x | ‖pairComplex x / (√2 : ℝ) - a‖ ≤ u} := by
  let c : ℂ := (√2 : ℝ) * a
  let R : Set (ℝ × ℝ) := Icc (c.re - u) (c.re + u) ×ˢ Icc (c.im - u) (c.im + u)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hsqrt : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm (x) (hx : x ∈ R) := norm_pair_complex_sub_le c x hu hx
  have hsubset : R ⊆ {x | ‖pairComplex x / (√2 : ℝ) - a‖ ≤ u} := by
    intro x hx
    change ‖pairComplex x / (√2 : ℝ) - a‖ ≤ u
    have hnz : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt.ne'
    rw [show pairComplex x / (√2 : ℝ) - a = (pairComplex x - c) / (√2 : ℝ) by
      dsimp [c]; field_simp [hnz]]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt, div_le_iff₀ hsqrt,
      mul_comm u]
    exact hnorm x hx
  refine le_trans ?_ (measure_mono hsubset)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity
    (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), withDensity_apply _ hR]
  have hpdf (x : ℝ × ℝ) (hx : x ∈ R) :
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-4)) ≤
        gaussianPDF 0 1 x.1 * gaussianPDF 0 1 x.2 := by
    have hc : ‖c‖ ≤ √2 := by
      rw [show c = (√2 : ℝ) * a by rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqrt]
      simpa using mul_le_mul_of_nonneg_left ha hsqrt.le
    have hxnorm : ‖pairComplex x‖ ≤ √2 * 2 := by
      have htri := norm_add_le (pairComplex x - c) c
      rw [sub_add_cancel] at htri
      nlinarith [hnorm x hx, mul_le_mul_of_nonneg_left hu₁ hsqrt.le]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hxnorm 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    rw [gaussianPairPDF]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have hlow := setLIntegral_mono' (μ := (volume : Measure ℝ).prod volume) hR hpdf
  refine le_trans ?_ hlow
  rw [lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod]
  have hlen (r : ℝ) : r + u - (r - u) = 2 * u := by ring
  simp only [Real.volume_Icc, hlen]
  have hlenNonneg : 0 ≤ 2 * u := by positivity
  have hdensity : 0 ≤ (2 * Real.pi)⁻¹ * Real.exp (-4) := by positivity
  rw [← ENNReal.ofReal_mul hlenNonneg, ← ENNReal.ofReal_mul hdensity]
  apply ENNReal.ofReal_le_ofReal
  calc
    u ^ 2 / 100 = u ^ 2 * (1 / 100) := by ring
    _ ≤ u ^ 2 * (4 * ((2 * Real.pi)⁻¹ * Real.exp (-4))) :=
      mul_le_mul_of_nonneg_left gaussianDisk_numerical (sq_nonneg u)
    _ = _ := by ring

end PEPSProofs.GaugeGrouping
