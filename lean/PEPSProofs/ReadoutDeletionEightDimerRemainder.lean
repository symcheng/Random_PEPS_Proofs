import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! Exact Taylor remainders used in the angular Wishart dimer estimate. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

def readoutDimerTaylor (t : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 10, (Nat.choose (t + j - 1) j : ℝ) * (1 - x) ^ j

/-- The degree-nine Taylor polynomial for the inverse square has a
nonnegative remainder with two terms. -/
theorem readoutDimer_inverse_square_remainder {x : ℝ} (hx : x ≠ 0) :
    (x ^ 2)⁻¹ = readoutDimerTaylor 2 x + (1 - x) ^ 10 * ((x ^ 2)⁻¹ + 10 * x⁻¹) := by
  norm_num [readoutDimerTaylor, Finset.sum_range_succ, Nat.choose]
  field_simp [hx]
  ring

/-- The degree-nine Taylor polynomial for the inverse cube has a
nonnegative remainder with the first three coefficients of the
tail expansion. -/
theorem readoutDimer_inverse_cube_remainder {x : ℝ} (hx : x ≠ 0) :
    (x ^ 3)⁻¹ = readoutDimerTaylor 3 x + (1 - x) ^ 10 * ((x ^ 3)⁻¹ + 10 * (x ^ 2)⁻¹ + 55 * x⁻¹) := by
  norm_num [readoutDimerTaylor, Finset.sum_range_succ, Nat.choose]
  field_simp [hx]
  ring

private theorem readoutDimer_remainder_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : ∀ᵐ x ∂μ, 0 < X x) (k : ℕ)
    (ha : MemLp (fun x ↦ (1 - X x) ^ (10 : ℕ)) 2 μ)
    (hb : MemLp (fun x ↦ (X x ^ k)⁻¹) 2 μ) :
    (∫ x, (1 - X x) ^ 10 * (X x ^ k)⁻¹ ∂μ) ≤
      Real.sqrt (∫ x, (1 - X x) ^ 20 ∂μ) * Real.sqrt (∫ x, (X x ^ (2 * k))⁻¹ ∂μ) := by
  have hn : 0 ≤ᵐ[μ] fun x ↦ (1 - X x) ^ (10 : ℕ) := ae_of_all _ fun _ ↦ by positivity
  have hn' : 0 ≤ᵐ[μ] fun x ↦ (X x ^ k)⁻¹ := hX.mono fun _ hx ↦ by positivity
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hn hn'
    (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_ofNat, ← pow_mul, show (10 : ℕ) * 2 = 20 by norm_num,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound ⊢
  exact hBound

/-- Inverse-square angular estimate from the certified polynomial
moments and Cauchy–Schwarz bounds on the two tail terms. -/
theorem readoutDimer_inverse_second_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : ∀ᵐ x ∂μ, 0 < X x)
    (hPoly : Integrable (fun x ↦ readoutDimerTaylor 2 (X x)) μ)
    (hCenter : MemLp (fun x ↦ (1 - X x) ^ (10 : ℕ)) 2 μ)
    (hOne : MemLp (fun x ↦ (X x)⁻¹) 2 μ) (hTwo : MemLp (fun x ↦ (X x ^ (2 : ℕ))⁻¹) 2 μ) :
    (∫ x, (X x ^ 2)⁻¹ ∂μ) ≤ (∫ x, readoutDimerTaylor 2 (X x) ∂μ) +
      Real.sqrt (∫ x, (1 - X x) ^ 20 ∂μ) *
        (Real.sqrt (∫ x, (X x ^ 4)⁻¹ ∂μ) + 10 * Real.sqrt (∫ x, (X x ^ 2)⁻¹ ∂μ)) := by
  let f (x : Ω) := (1 - X x) ^ (10 : ℕ)
  let r (k : ℕ) (x : Ω) := (X x ^ k)⁻¹
  have h₁ := readoutDimer_remainder_holder μ X hX 1 hCenter
    (by simpa only [pow_one] using hOne)
  have h₂ := readoutDimer_remainder_holder μ X hX 2 hCenter hTwo
  have hI₁ : Integrable (fun x ↦ f x * r 1 x) μ :=
    hCenter.integrable_mul (by simpa only [r, pow_one] using hOne)
  have hI₂ : Integrable (fun x ↦ f x * r 2 x) μ :=
    hCenter.integrable_mul hTwo
  have heq : (fun x ↦ (X x ^ (2 : ℕ))⁻¹) =ᵐ[μ]
      (fun x ↦ readoutDimerTaylor 2 (X x) + ((f x * r 2 x) + 10 * (f x * r 1 x))) := by
    filter_upwards [hX] with x hx
    simp only [f, r, pow_one]
    exact (readoutDimer_inverse_square_remainder hx.ne').trans (by ring)
  have hI := hI₁.const_mul 10
  have hRest : Integrable (fun x ↦ f x * r 2 x + 10 * (f x * r 1 x)) μ := hI₂.add hI
  have hExact : (∫ x, (X x ^ (2 : ℕ))⁻¹ ∂μ) = (∫ x, readoutDimerTaylor 2 (X x) ∂μ) +
      ((∫ x, f x * r 2 x ∂μ) + 10 * ∫ x, f x * r 1 x ∂μ) := by
    rw [integral_congr_ae heq, integral_add hPoly hRest, integral_add hI₂ hI, integral_const_mul]
  refine hExact.trans_le ?_
  simp only [show 2 * 2 = 4 by decide] at h₂
  simp only [pow_one, Nat.mul_one] at h₁
  simp only [f, r, pow_one]
  rw [mul_add, mul_left_comm _ 10]
  exact add_le_add_right (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (10 : ℝ)))) _

/-- Inverse-cube angular estimate from the certified polynomial
moments and Cauchy–Schwarz bounds on the three tail terms. -/
theorem readoutDimer_inverse_third_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : ∀ᵐ x ∂μ, 0 < X x)
    (hPoly : Integrable (fun x ↦ readoutDimerTaylor 3 (X x)) μ)
    (hCenter : MemLp (fun x ↦ (1 - X x) ^ (10 : ℕ)) 2 μ)
    (hOne : MemLp (fun x ↦ (X x)⁻¹) 2 μ) (hTwo : MemLp (fun x ↦ (X x ^ (2 : ℕ))⁻¹) 2 μ)
    (hThree : MemLp (fun x ↦ (X x ^ (3 : ℕ))⁻¹) 2 μ) :
    (∫ x, (X x ^ 3)⁻¹ ∂μ) ≤ (∫ x, readoutDimerTaylor 3 (X x) ∂μ) +
      Real.sqrt (∫ x, (1 - X x) ^ 20 ∂μ) *
        (Real.sqrt (∫ x, (X x ^ 6)⁻¹ ∂μ) + 10 * Real.sqrt (∫ x, (X x ^ 4)⁻¹ ∂μ) +
          55 * Real.sqrt (∫ x, (X x ^ 2)⁻¹ ∂μ)) := by
  let f (x : Ω) := (1 - X x) ^ (10 : ℕ)
  let r (k : ℕ) (x : Ω) := (X x ^ k)⁻¹
  have h₁ := readoutDimer_remainder_holder μ X hX 1 hCenter
    (by simpa only [pow_one] using hOne)
  have h₂ := readoutDimer_remainder_holder μ X hX 2 hCenter hTwo
  have h₃ := readoutDimer_remainder_holder μ X hX 3 hCenter hThree
  have hI₁ : Integrable (fun x ↦ f x * r 1 x) μ :=
    hCenter.integrable_mul (by simpa only [r, pow_one] using hOne)
  have hI₂ : Integrable (fun x ↦ f x * r 2 x) μ := hCenter.integrable_mul hTwo
  have hI₃ : Integrable (fun x ↦ f x * r 3 x) μ := hCenter.integrable_mul hThree
  have heq : (fun x ↦ (X x ^ (3 : ℕ))⁻¹) =ᵐ[μ]
      (fun x ↦ readoutDimerTaylor 3 (X x) + ((f x * r 3 x + 10 * (f x * r 2 x)) + 55 * (f x * r 1 x))) := by
    filter_upwards [hX] with x hx
    simp only [f, r, pow_one]
    exact (readoutDimer_inverse_cube_remainder hx.ne').trans (by ring)
  have hI₁' := hI₁.const_mul 55
  have hI₂' := hI₂.const_mul 10
  have hRestA : Integrable (fun x ↦ f x * r 3 x + 10 * (f x * r 2 x)) μ := hI₃.add hI₂'
  have hRest : Integrable (fun x ↦ (f x * r 3 x + 10 * (f x * r 2 x)) + 55 * (f x * r 1 x)) μ :=
    hRestA.add hI₁'
  have hExact : (∫ x, (X x ^ (3 : ℕ))⁻¹ ∂μ) = (∫ x, readoutDimerTaylor 3 (X x) ∂μ) +
      (((∫ x, f x * r 3 x ∂μ) + 10 * ∫ x, f x * r 2 x ∂μ) + 55 * ∫ x, f x * r 1 x ∂μ) := by
    rw [integral_congr_ae heq, integral_add hPoly hRest, integral_add hRestA hI₁',
      integral_add hI₃ hI₂', integral_const_mul, integral_const_mul]
  refine hExact.trans_le ?_
  simp only [show 2 * 3 = 6 by decide] at h₃
  simp only [show 2 * 2 = 4 by decide] at h₂
  simp only [pow_one, Nat.mul_one] at h₁
  simp only [f, r, pow_one, mul_add, mul_left_comm _ (10 : ℝ), mul_left_comm _ (55 : ℝ)]
  exact add_le_add_right (add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₂ (by norm_num : 0 ≤ (10 : ℝ))))
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (55 : ℝ)))) _

end PEPSProofs.ReadoutBorn
