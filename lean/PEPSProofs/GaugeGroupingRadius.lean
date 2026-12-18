import Mathlib.Analysis.Complex.Exponential

/-! Choosing the entrywise radius independently of the rectangle's width. -/

namespace PEPSProofs.GaugeGrouping

/-- Given a target perturbation bound and fixed dimensional constants, a disk radius
of the form `c / w` works uniformly at every positive width. -/
theorem exists_uniform_rectangleRadius (H K δ : ℝ) (e : ℕ) (hH : 0 < H)
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ w : ℕ, 0 < w → c / w ≤ 1 ∧
      H * w * K * (c / w) * (2 * K) ^ e * (1 + K * (c / w)) ^ w ≤ δ := by
  let T := H * K * (2 * K) ^ e
  let c := min 1 (δ / (T * Real.exp K))
  have hT : 0 < T := by dsimp [T]; positivity
  have hc : 0 < c := lt_min zero_lt_one (div_pos hδ (mul_pos hT (Real.exp_pos _)))
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcδ : c * (T * Real.exp K) ≤ δ :=
    (le_div_iff₀ (mul_pos hT (Real.exp_pos K))).1 (min_le_right _ _)
  refine ⟨c, hc, fun w hw ↦ ?_⟩
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hw
  constructor
  · exact (div_le_iff₀ hw').2 (by simpa using hc₁.trans hwr)
  · have hpow : (1 + K * (c / w)) ^ w ≤ Real.exp (K * c) := by
      calc
        _ ≤ Real.exp (K * (c / w)) ^ w := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (K * (c / w))]) _
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [hw'.ne']
    have hexp : Real.exp (K * c) ≤ Real.exp K := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hc₁ (zero_le_one.trans hK)).trans_eq (mul_one _))
    have hpre : H * w * K * (c / w) * (2 * K) ^ e = c * T := by
      dsimp [T]
      field_simp [hw'.ne']
    rw [hpre]
    calc
      _ ≤ (c * T) * Real.exp K := mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)
      _ ≤ δ := by rwa [mul_assoc]

end PEPSProofs.GaugeGrouping
