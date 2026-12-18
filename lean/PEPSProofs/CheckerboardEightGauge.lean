import PEPSProofs.CheckerboardEightBudget
import PEPSProofs.CheckerboardNineGauge

/-! Translate the integer test to spin rows, keeping the degree of the support before cutting the seam. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

def gauge (c : Fin 2) (σ : WickSpin) : ℝ := (numerator c σ : ℝ) / scale

def boundary (σ : WickSpin) : ℝ := (8 : ℝ)⁻¹ ^ (wickSpinLength σ - 1)

def coeff (c : Fin 2) (d i : ℕ) (τ : WickSpin) : ℝ :=
  gauge c τ ^ (d - i) * boundary τ ^ (4 - d)

theorem gauge_pos (c : Fin 2) (σ : WickSpin) : 0 < gauge c σ := by
  have hn := (gauge_bounds c σ).1
  exact div_pos (by exact_mod_cast hn) (by norm_num [scale])

theorem boundary_bounds (c : Fin 2) (σ : WickSpin) :
    (64 : ℝ)⁻¹ ≤ boundary σ ∧ boundary σ ≤ gauge c σ ∧ gauge c σ ≤ 1 := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  obtain ⟨_, hu, hl⟩ := gauge_bounds c σ
  unfold gauge boundary
  refine ⟨?_, ?_, (div_le_one hs).mpr (by exact_mod_cast hu)⟩
  · have h := CheckerboardNine.length_bound σ
    interval_cases wickSpinLength σ <;> norm_num
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) hs, one_mul]
  exact_mod_cast hl

theorem boundary_eq {τ : WickSpin} (ht : τ ∈ wickSpinStates) :
    boundary τ = (8 : ℝ) ^ (3 - wickSpinLength τ) / 8 ^ 2 := by
  have h := wickSpinLength_pos_of_mem τ ht
  have hu := CheckerboardNine.length_bound τ
  unfold boundary
  interval_cases wickSpinLength τ <;> norm_num

theorem row_eq (c : Fin 2) (d i : ℕ) (σ : WickSpin) :
    (row c d i σ : ℝ) / denom c d i =
      ∑ τ ∈ wickSpinStates, coeff c d i τ * wickSpinEdgeWeight 8 σ τ ^ i *
        (rank c : ℝ)⁻¹ ^ wickSpinLength τ := by
  have hr : 0 < (rank c : ℝ) := by exact_mod_cast rank_pos c
  rw [row, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ ht ↦ ?_
  rw [coeff, gauge, boundary_eq ht, wickSpinEdgeWeight,
    ← CheckerboardNine.reverse_power (by norm_num : (0 : ℝ) < 8) (wickSpinDistance_le_three σ τ),
    ← CheckerboardNine.reverse_power hr (CheckerboardNine.length_bound τ),
    div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  unfold denom
  push_cast
  norm_num

theorem base_row (ht : Checked) (c : Fin 2) {d i : ℕ} (hd : d ≤ 4)
    (hi : i = 1 ∨ i = 2) (hid : i ≤ d) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    (∑ τ ∈ wickSpinStates, coeff c d i τ * wickSpinEdgeWeight 8 σ τ ^ i *
        (rank c : ℝ)⁻¹ ^ wickSpinLength τ) ≤
      gauge (1 - c) σ ^ i * tariff c d i := by
  have h := ht c (Finset.mem_univ _) _ (mem_profiles hd hi hid) σ hσ
  have hs : 0 < scale := by decide
  have hr := rank_pos c
  rw [← row_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (poly_le c d i) (pow_nonneg (gauge_pos _ _).le i))
  rw [gauge, div_pow, div_mul_div_comm,
    div_le_div_iff₀ (by unfold denom; positivity) (by positivity)]
  exact_mod_cast h

theorem spin_row (ht : Checked) {D : ℝ} (hD : 8 ≤ D) (c : Fin 2)
    {d i p : ℕ} (hd : d ≤ 4) (hi : i = 1 ∨ i = 2) (hid : i ≤ d)
    (hp : rank c ≤ p) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    (∑ τ ∈ wickSpinStates, coeff c d i τ * wickSpinEdgeWeight D σ τ ^ i *
        (p : ℝ)⁻¹ ^ wickSpinLength τ) ≤
      gauge (1 - c) σ ^ i * tariff c d i := by
  have hr : 0 < (rank c : ℝ) := by exact_mod_cast rank_pos c
  refine le_trans (Finset.sum_le_sum fun τ _ ↦ ?_) (base_row ht c hd hi hid hσ)
  have hg := gauge_pos c τ
  have h := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hD) (wickSpinDistance σ τ)
  have hw : 0 ≤ coeff c d i τ := by unfold coeff boundary; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h i) hw)
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (by exact_mod_cast hp : (rank c : ℝ) ≤ p)) _)
    (by positivity) (mul_nonneg hw (pow_nonneg (wickSpinEdgeWeight_nonneg (by norm_num) _ _) _))

end PEPSProofs.ReadoutBorn.CheckerboardEight
