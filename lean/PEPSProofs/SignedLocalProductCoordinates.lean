import QICLean.Probability.ComplexGaussian.RatioTail
import Mathlib.Tactic

/-! Convert an entrywise real Gaussian cube into a Frobenius ball
for the complex site law in `app:separatortubes`. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory QICLean.ComplexGaussian
noncomputable section

variable {I : Type} [Fintype I]

/-- Undo the factor of √2 in the circular complex normal. -/
def siteCenter (z : I → ℂ) : Sample I :=
  WithLp.toLp 2 fun i ↦ Real.sqrt 2 * (if i.2 = 0 then (z i.1).re else (z i.1).im)

theorem coordinate_siteCenter (z : I → ℂ) (i : I) :
    coordinate i (siteCenter z) = z i := by
  rw [coordinate_apply, div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
  simp only [siteCenter, WithLp.ofLp_toLp, ↓reduceIte, one_ne_zero, Complex.ofReal_mul]
  linear_combination (Real.sqrt 2 : ℂ) * (Complex.re_add_im (z i))

theorem siteCenter_bound {z : I → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (k : I × Fin 2) :
    |siteCenter z k| ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  simp only [siteCenter, WithLp.ofLp_toLp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_).trans hs
  split
  · exact (Complex.abs_re_le_norm _).trans (hz _)
  · exact (Complex.abs_im_le_norm _).trans (hz _)

/-- Frobenius ball of squared radius ρ, in the same convention as endpointBall. -/
def siteBall (z : I → ℂ) (ρ : ℝ) : Set (Sample I) :=
  {ω | ∑ i, ‖coordinate i ω - z i‖ ^ 2 ≤ ρ}

theorem measurableSet_siteBall (z : I → ℂ) (ρ : ℝ) : MeasurableSet (siteBall z ρ) := by
  refine measurableSet_le ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  unfold coordinate linearField realField
  fun_prop

/-- A cube of half-width δ/8 in the 64 original real coordinates
lies in a ball of radius δ in the 32 complex entries. -/
theorem cube_subset_siteBall (hI : Fintype.card I = 32) (z : I → ℂ) (δ : ℝ) :
    {x : Sample I | ∀ k, |x k - siteCenter z k| ≤ δ / 8} ⊆ siteBall z (δ ^ 2) := by
  intro x hx
  have hs (k : I × Fin 2) : ((x - siteCenter z) k) ^ 2 ≤ (δ / 8) ^ 2 := by
    change (x k - siteCenter z k) ^ 2 ≤ _
    rw [← sq_abs (x k - siteCenter z k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx k) _
  change (∑ i, ‖coordinate i x - z i‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ _i : I, (δ / 8) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have he : coordinate i x - z i = coordinate i (x - siteCenter z) := by
        conv_lhs => rhs; rw [← coordinate_siteCenter z i]
        simp only [coordinate_apply, PiLp.sub_apply, Complex.ofReal_sub]
        ring
      rw [he, norm_coordinate_sq]
      linarith only [hs (i, 0), hs (i, 1)]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, hI, nsmul_eq_mul]
      norm_num
      nlinarith [sq_nonneg δ]

end

end PEPSProofs.SignedLocalProduct
