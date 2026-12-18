import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Deterministic projection in `bias:eq:pairedprojection`. In the original
basis the mean vector occurs in both physical rows. Their average and half
difference separate the mean from the centered component. -/

noncomputable section

namespace PEPSProofs.BiasConstant

variable {I J : Type*} [Fintype I]

/-- Squared norm of the mean in a single physical row. -/
def meanNormSq (m : I → ℂ) : ℝ := ∑ i, Complex.normSq (m i)

/-- Coefficient of a row in the direction of its unnormalized mean. -/
def projectedRow (m x : I → ℂ) : ℂ :=
  (∑ i, star (m i) * x i) / (meanNormSq m : ℂ)

/-- The environment contributes the same coefficients in both rows. -/
def projectedCoeff (m : I → ℂ) (a : I → J → ℂ) (j : J) : ℂ :=
  projectedRow m (fun i ↦ a i j)

theorem projectedRow_sum [Fintype J] (m : I → ℂ) (a : I → J → ℂ) (z : J → ℂ) :
    projectedRow m (fun i ↦ ∑ j, a i j * z j) = ∑ j, projectedCoeff m a j * z j := by
  simp only [projectedCoeff, projectedRow, Finset.mul_sum, ← mul_assoc, div_mul_eq_mul_div,
    Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem row_inner_le (m x : I → ℂ) :
    Complex.normSq (∑ i, star (m i) * x i) ≤ meanNormSq m * ∑ i, Complex.normSq (x i) := by
  simp only [meanNormSq, Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, Complex.star_def, Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖m i‖) (fun i ↦ ‖x i‖)

/-- A simultaneous lower bound for the two rows before taking reciprocals
in `bias:eq:pairedprojection`. -/
theorem paired_projection (m : I → ℂ) (ξ : Fin 2 → I → ℂ) (hm : 0 < meanNormSq m) :
    meanNormSq m * (∑ s, Complex.normSq (1 + projectedRow m (ξ s))) ≤
      ∑ s, ∑ i, Complex.normSq (m i + ξ s i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h : (∑ i, star (m i) * (m i + ξ s i)) =
      (meanNormSq m : ℂ) * (1 + projectedRow m (ξ s)) := by
    rw [mul_add, mul_one, projectedRow, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')]
    simp only [mul_add, Finset.sum_add_distrib, meanNormSq, Complex.ofReal_sum,
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hcs := row_inner_le m (fun i ↦ m i + ξ s i)
  rw [h, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc] at hcs
  exact (mul_le_mul_iff_right₀ hm).mp hcs

/-- In the original basis, taking the half sum and half difference
cancels the mean in exactly one physical component. -/
theorem paired_projection_split (g : Fin 2 → ℂ) :
    (∑ s, Complex.normSq (1 + g s)) =
      2 * (Complex.normSq (1 + (g 0 + g 1) / 2) + Complex.normSq ((g 0 - g 1) / 2)) := by
  simp only [Fin.sum_univ_two, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  ring

end PEPSProofs.BiasConstant
