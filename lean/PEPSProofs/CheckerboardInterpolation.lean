import PEPSProofs.CheckerboardPercolation
import PEPSProofs.ReadoutContourCountTorusTail

/-! Interpolate the site and polygon estimates on each rooted support.
Both estimates use the same seam weight. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardProfile

/-- Integer powers avoid any choice of a real logarithm at zero. -/
theorem mixed_weight_le {x t u v a b : ℝ} {i j : ℕ}
    (hij : 0 < i + j) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (h₁ : x ^ (i + j) ≤ u ^ i * a ^ j)
    (h₂ : t ^ (i + j) ≤ v ^ i * b ^ j) (n k : ℕ) :
    x ^ n * t ^ k ≤ u ^ n * v ^ k + a ^ n * b ^ k := by
  have hp : 0 ≤ u ^ n * v ^ k := by positivity
  have hq : 0 ≤ a ^ n * b ^ k := by positivity
  apply le_of_pow_le_pow_left₀ hij.ne' (add_nonneg hp hq)
  calc
    _ = (x ^ (i + j)) ^ n * (t ^ (i + j)) ^ k := by
      rw [mul_pow, pow_right_comm x, pow_right_comm t]
    _ ≤ (u ^ i * a ^ j) ^ n * (v ^ i * b ^ j) ^ k :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n)
        (pow_le_pow_left₀ (by positivity) h₂ k) (by positivity) (by positivity)
    _ = (u ^ n * v ^ k) ^ i * (a ^ n * b ^ k) ^ j := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm i n, Nat.mul_comm i k,
        Nat.mul_comm j n, Nat.mul_comm j k]
      ring
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hp (le_add_of_nonneg_right hq) _)
        (pow_le_pow_left₀ hq (le_add_of_nonneg_left hp) _) (by positivity) (by positivity)

/-- The two majorants may have different size cutoffs and constants. -/
theorem mixed_tail {x t u v a b H ρ : ℝ} {i j : ℕ}
    (hij : 0 < i + j) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hH : 1 ≤ H)
    (h₁ : x ^ (i + j) ≤ u ^ i * a ^ j) (h₂ : t ^ (i + j) ≤ v ^ i * b ^ j)
    (hsite : DenseBathTail u v H ρ) (hpoly : DenseBathTail a b H ρ) :
    DenseBathTail x t H ρ := by
  obtain ⟨L₁, C₁, hc, h⟩ := hsite
  obtain ⟨L₂, C₂, hd, g⟩ := hpoly
  refine ⟨max L₁ L₂, C₁ + C₂, add_pos hc hd, ?_⟩
  intro L _ _ _ root R sizes hL hR
  rw [add_mul]
  apply le_trans _ (add_le_add (h L root R sizes (le_of_max_le_left hL) hR)
    (g L root R sizes (le_of_max_le_right hL) hR))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mixed_weight_le hij hu hv ha hb hx ht h₁ h₂ n _)
    (Real.rpow_nonneg (zero_le_one.trans hH) _)

/-- The polygon series is an explicit input, so this step can be audited
independently of the finite word enumeration defining its bound. -/
theorem mixed_tail_of_caps {x t X T H ρ : ℝ}
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (46 / 125 : ℝ) ^ (2 * k + 4)))
    (hG : elementaryPolygonSeries (46 / 125) ≤ 469 / 10000)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hH : 1 ≤ H) (hρ : 9999 / 10000 < ρ) (hρ₁ : ρ < 1)
    (hxX : x ≤ X) (htT : t ≤ T)
    (hc : ∃ i j : ℕ, 0 < i + j ∧ X ^ (i + j) ≤ (344 / 1000) ^ i * (955 / 1000) ^ j ∧
      T ^ (i + j) ≤ (6555 / 10000) ^ i * (46 / 125) ^ j) :
    DenseBathTail x t H ρ := by
  obtain ⟨i, j, hij, hX, hT⟩ := hc
  refine mixed_tail hij (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx ht hH
    ((pow_le_pow_left₀ hx hxX _).trans hX) ((pow_le_pow_left₀ ht htT _).trans hT) ?_ ?_
  · exact site_tail (by norm_num : (0 : ℝ) < 3445 / 10000) (by norm_num)
      (by norm_num) (by norm_num) hH (lt_trans (by norm_num) hρ) hρ₁
  refine weighted_rootedTorusSupportTail_of_summable (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs hH hρ₁ (lt_trans ?_ hρ)
  rw [div_self (by norm_num : (46 / 125 : ℝ) ≠ 0), max_self, one_pow, mul_one]
  linarith only [hG]

end PEPSProofs.ReadoutBorn.CheckerboardProfile
