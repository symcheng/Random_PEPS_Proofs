import PEPSProofs.CheckerboardNineRows

/-! Interpret the D = 9 integer certificate with real edge weights and physical ranks. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def gauge (σ : WickSpin) : ℝ := numerator σ / 100000

def price (i : ℕ) : ℝ := rowNumerator i / 1000000

def physical (r : ℕ) : ℝ := rankNumerator r / 1000000

theorem length_bound (σ : WickSpin) : wickSpinLength σ ≤ 3 := by
  simpa [wickSpinDistance] using wickSpinDistance_le_three (1 : WickSpin) σ

theorem boundary {D : ℝ} (hD : 9 ≤ D) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    D⁻¹ ^ (wickSpinLength σ - 1) ≤ gauge σ ∧ gauge σ ≤ 1 := by
  have hl := wickSpinLength_pos_of_mem σ hσ
  have hu := length_bound σ
  have h : D⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hD
  unfold gauge numerator
  refine ⟨(pow_le_pow_left₀ (by positivity) h _).trans ?_, ?_⟩ <;>
    interval_cases wickSpinLength σ <;> norm_num

theorem reverse_power {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≤ 3) :
    x ^ (3 - n) / x ^ 3 = x⁻¹ ^ n := by
  rw [inv_pow, div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity),
    ← pow_add, Nat.sub_add_cancel hn]

theorem row_eq (σ : WickSpin) (i r : ℕ) (hr : 0 < r) :
    (row σ i r : ℝ) / denom i r =
      ∑ τ ∈ wickSpinStates,
        gauge τ ^ (4 - i) * wickSpinEdgeWeight 9 σ τ ^ i * (r : ℝ)⁻¹ ^ wickSpinLength τ := by
  rw [row, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [gauge, wickSpinEdgeWeight,
    ← reverse_power (by norm_num : (0 : ℝ) < 9) (wickSpinDistance_le_three σ τ),
    ← reverse_power (by positivity : 0 < (r : ℝ)) (length_bound τ), div_pow, div_pow,
    div_mul_div_comm, div_mul_div_comm]
  unfold denom
  push_cast
  norm_num

theorem base_row {σ : WickSpin} (hσ : σ ∈ wickSpinStates) {i r : ℕ}
    (hi : i = 1 ∨ i = 2) (hr : r = 1 ∨ r = 2) :
    (∑ τ ∈ wickSpinStates,
      gauge τ ^ (4 - i) * wickSpinEdgeWeight 9 σ τ ^ i * (r : ℝ)⁻¹ ^ wickSpinLength τ) ≤
      gauge σ ^ i * price i * physical r ^ 2 := by
  have h := checked σ hσ i (by simpa using hi) r (by simpa using hr)
  have hr₀ : 0 < r := by omega
  have he : (1000000 : ℝ) * 1000000 ^ 2 = 1000000 ^ 3 := by norm_num
  rw [← row_eq σ i r hr₀, gauge, price, physical, div_pow, div_pow,
    div_mul_div_comm, div_mul_div_comm, mul_assoc (_ ^ i) 1000000, he,
    div_le_div_iff₀ (by unfold denom; positivity) (by positivity)]
  exact_mod_cast h

theorem spin_row {D : ℝ} (hD : 9 ≤ D) {σ : WickSpin} (hσ : σ ∈ wickSpinStates)
    {i r p : ℕ} (hi : i = 1 ∨ i = 2) (hr : r = 1 ∨ r = 2) (hp : r ≤ p) :
    (∑ τ ∈ wickSpinStates,
      gauge τ ^ (4 - i) * wickSpinEdgeWeight D σ τ ^ i * (p : ℝ)⁻¹ ^ wickSpinLength τ) ≤
      gauge σ ^ i * price i * physical r ^ 2 := by
  have hr₀ : 0 < r := by omega
  refine le_trans (Finset.sum_le_sum fun τ _ ↦ ?_) (base_row hσ hi hr)
  have hg : 0 ≤ gauge τ := by unfold gauge; positivity
  have h := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hD) (wickSpinDistance σ τ)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h i) (by positivity))
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (by exact_mod_cast hp : (r : ℝ) ≤ p)) _) (by positivity)
    (mul_nonneg (by positivity) (pow_nonneg (wickSpinEdgeWeight_nonneg (by norm_num) _ _) _))

theorem two_predecessors {D : ℝ} (hD : 9 ≤ D) {σ η : WickSpin}
    (hσ : σ ∈ wickSpinStates) (hη : η ∈ wickSpinStates)
    {r p : ℕ} (hr : r = 1 ∨ r = 2) (hp : r ≤ p) :
    (∑ τ ∈ wickSpinStates, gauge τ ^ 2 *
      (wickSpinEdgeWeight D σ τ * wickSpinEdgeWeight D η τ) * (p : ℝ)⁻¹ ^ wickSpinLength τ) ≤
      gauge σ * gauge η * price 2 * physical r ^ 2 := by
  have h₁ := spin_row hD hσ (Or.inr rfl : 2 = 1 ∨ 2 = 2) hr hp
  have h₂ := spin_row hD hη (Or.inr rfl : 2 = 1 ∨ 2 = 2) hr hp
  have hpos (π : WickSpin) : 0 < gauge π := by
    unfold gauge numerator
    split <;> positivity
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (hpos σ)) (hpos η))
  refine le_trans ?_ (le_trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (gauge η)))
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (gauge σ)))) (le_of_eq (by ring)))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  norm_num only [Nat.reduceSub]
  have h := mul_le_mul_of_nonneg_right
    (two_mul_le_add_sq (gauge η * wickSpinEdgeWeight D σ τ)
      (gauge σ * wickSpinEdgeWeight D η τ))
    (by positivity : 0 ≤ gauge τ ^ 2 * (p : ℝ)⁻¹ ^ wickSpinLength τ)
  linarith only [h]

end PEPSProofs.ReadoutBorn.CheckerboardNine
