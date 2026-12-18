import PEPSProofs.CheckerboardEightActivity

/-! Square-root cost at the true degree and boundary. No independence estimate
on the contour or a lower bound on its size is needed. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal ComplexOrder

def price (L n b : ℕ) (s : ℝ) : ℝ :=
  42 ^ (1 / 2 : ℝ) * 8192 ^ ((n : ℝ) / L) *
    Real.exp (s + (premium - Real.log 8) * b / 2)

theorem price_pos (L n b : ℕ) (s : ℝ) : 0 < price L n b s := by
  unfold price
  positivity

theorem root_bound {D : ℕ} (hD : 8 ≤ D) (L n b : ℕ) (s : ℝ) :
    (42 * ((D : ℝ)⁻¹ ^ b * (extra ^ ((b : ℝ) / 2) * 8192 ^ (2 * (n : ℝ) / L)) *
      Real.exp (2 * s))) ^ (1 / 2 : ℝ) ≤ price L n b s := by
  have hd : 0 < D := by omega
  have he : 0 < extra := (Real.exp_pos _)
  have hg := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by exact_mod_cast hD : 8 ≤ (D : ℝ))) (Nat.cast_nonneg b)
  apply (Real.log_le_log_iff (by positivity) (price_pos L n b s)).mp
  unfold price
  repeat' first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_pow]
    | rw [Real.log_inv]
    | rw [Real.log_exp]
  rw [extra, Real.log_exp]
  simp only [div_eq_mul_inv]
  linarith only [hg]

variable {L D : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def totalCost (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) : ℝ :=
  ∑ x ∈ S, cost (color he phase x) (supportDegree Γ S x)

omit [Fact (2 < L)] [LinearOrder TV] in
theorem cost_product (he : 2 ∣ L) (phase : ZMod 2) (S : Finset TV) :
    (∏ x ∈ S, base (color he phase x) (supportDegree Γ S x)) =
      Real.exp (2 * totalCost he phase S) := by
  simp only [base, totalCost, Real.exp_sum, Finset.mul_sum]

theorem price_activity (ht : Checked) (hD : 8 ≤ D) (he : 2 ∣ L) (phase : ZMod 2)
    (H K : Finset TV) (y : H → Fin 2) (hHK : H ⊆ K) (hK : ∀ x ∈ K, color he phase x = 0)
    (B S : Finset TV) (v : TV) (hv : v ∈ S) (hvK : v ∈ K)
    (hS : ((Γ).induce (S : Set TV)).Connected) (a : Fin 2) :
    (∫⁻ z, deletionSharpActivity 0 (history H y) B S v a z ^ (2 : ℕ) ∂gaussianGraphLaw Γ D 2) ^
        (1 / 2 : ℝ) ≤
      ENNReal.ofReal (price L S.card (supportBoundaryCount Γ S) (totalCost he phase S)) := by
  have hd : 0 < D := by omega
  have hex : 0 < extra := Real.exp_pos _
  have h := activity ht hD he phase H K y hHK hK B S v hv hvK hS a
  dsimp only at h
  rw [cost_product] at h
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (root_bound hD _ _ _ _)

end PEPSProofs.ReadoutBorn.CheckerboardEight
