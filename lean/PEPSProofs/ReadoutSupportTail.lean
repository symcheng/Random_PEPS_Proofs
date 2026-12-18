import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the size-indexed contour majorant with a uniform tail constant. -/

open Filter
open scoped BigOperators Topology

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The polynomial prefactor in the square-torus contour majorant. -/
def contourPrefactor (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) ^ 2

private theorem contourMajorant_summable {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ ↦ contourPrefactor n * r ^ n) := by
  have h_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 h_norm).mul_left (4 : ℝ)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h_norm).mul_left (4 : ℝ)
  have h₀ := summable_geometric_of_lt_one hr0 hr
  refine ((h₂.add h₁).add h₀).congr fun n ↦ ?_
  unfold contourPrefactor
  ring

/-- For any rate above the limiting contour base, the polynomially weighted
finite size tail is uniformly bounded by a constant times `ρ^R`. -/
theorem contourSupportTail {base H ρ : ℝ} (hb : 0 < base) (hρ : base < ρ) (hρ₁ : ρ < 1) (hH : 1 ≤ H) :
    ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (L R : ℕ) (S : Finset ℕ), L₀ ≤ L → (∀ n ∈ S, R ≤ n) →
      ∑ n ∈ S, contourPrefactor n * (base * H ^ ((L : ℝ)⁻¹)) ^ n ≤ C * ρ ^ R := by
  let θ := (base + ρ) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ : base < θ := by dsimp [θ]; linarith
  have hθρ : θ < ρ := by dsimp [θ]; linarith
  have hρ0 : 0 < ρ := hb.trans hρ
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h_lim_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_lim : Tendsto (fun n : ℕ ↦ base * H ^ ((n : ℝ)⁻¹)) atTop (𝓝 base) := by
    have h_sub := (Real.continuous_const_rpow hH0.ne').continuousAt.tendsto.comp h_lim_inv
    simpa only [Function.comp_apply, Real.rpow_zero, mul_one] using h_sub.const_mul base
  obtain ⟨L₀, h_L₀⟩ := eventually_atTop.mp (h_lim.eventually_lt_const hθ)
  let W (n : ℕ) := contourPrefactor n * (θ / ρ) ^ n
  have h_W (n : ℕ) : 0 ≤ W n := by unfold W contourPrefactor; positivity
  have h_sum : Summable W := contourMajorant_summable (by positivity) ((div_lt_one hρ0).mpr hθρ)
  have h_total : 0 ≤ ∑' n, W n := tsum_nonneg h_W
  refine ⟨L₀, 1 + ∑' n, W n, by linarith, ?_⟩
  intro L R S hL hR
  have h_b : 0 ≤ base * H ^ ((L : ℝ)⁻¹) := by positivity
  have h_bθ : base * H ^ ((L : ℝ)⁻¹) ≤ θ := (h_L₀ L hL).le
  have h_factor (n : ℕ) : θ ^ n = (θ / ρ) ^ n * ρ ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ hρ0.ne']
  calc
    _ ≤ ∑ n ∈ S, contourPrefactor n * θ ^ n :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_b h_bθ _) (sq_nonneg _)
    _ = ∑ n ∈ S, W n * ρ ^ n := by simp only [W, h_factor, mul_assoc]
    _ ≤ ∑ n ∈ S, W n * ρ ^ R := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (h_W n)
      exact pow_le_pow_of_le_one hρ0.le hρ₁.le (hR n hn)
    _ = (∑ n ∈ S, W n) * ρ ^ R := Finset.sum_mul _ _ _ |>.symm
    _ ≤ (1 + ∑' n, W n) * ρ ^ R :=
      mul_le_mul_of_nonneg_right ((h_sum.sum_le_tsum S (fun n _ ↦ h_W n)).trans (by linarith)) (by positivity)

end PEPSProofs.ReadoutBorn
