import PEPSProofs.CheckerboardEightGauge
import PEPSProofs.CheckerboardGaugeRows

/-! Normalize at both ends of an edge and bound distinct predecessor spins. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

abbrev Colored := Fin 2 × WickSpin

def edge (D : ℝ) (a b : Colored) : ℝ :=
  wickSpinEdgeWeight D a.2 b.2 / (gauge a.1 a.2 * gauge b.1 b.2)

def site (c : Fin 2) (d : ℕ) (τ : WickSpin) : ℝ :=
  gauge c τ ^ d * boundary τ ^ (4 - d) * (rank c : ℝ)⁻¹ ^ wickSpinLength τ

theorem site_nonneg (c : Fin 2) (d : ℕ) (τ : WickSpin) : 0 ≤ site c d τ := by
  have h := gauge_pos c τ
  unfold site boundary
  positivity

theorem edge_nonneg {D : ℝ} (hD : 0 ≤ D) (a b : Colored) : 0 ≤ edge D a b := by
  exact div_nonneg (wickSpinEdgeWeight_nonneg hD _ _) (mul_pos (gauge_pos _ _) (gauge_pos _ _)).le

theorem edge_comm (D : ℝ) (a b : Colored) : edge D a b = edge D b a := by
  rw [edge, edge, wickSpinEdgeWeight, wickSpinEdgeWeight, wickSpinDistance_comm a.2 b.2, mul_comm]

theorem normalized (ht : Checked) {D : ℝ} (hD : 8 ≤ D) (c : Fin 2)
    {d i : ℕ} (hd : d ≤ 4) (hi : i = 1 ∨ i = 2) (hid : i ≤ d)
    {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    (∑ τ ∈ wickSpinStates, site c d τ * edge D (1 - c, σ) (c, τ) ^ i) ≤ tariff c d i := by
  have h := spin_row ht hD c hd hi hid le_rfl hσ
  rw [mul_comm (gauge (1 - c) σ ^ i),
    ← div_le_iff₀ (pow_pos (gauge_pos (1 - c) σ) i), Finset.sum_div] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ ↦ ?_)) h
  simp only [site, edge, coeff, div_pow, mul_pow]
  rw [show gauge c τ ^ d = gauge c τ ^ (d - i) * gauge c τ ^ i by
    rw [← pow_add, Nat.sub_add_cancel hid]]
  field_simp [(gauge_pos c τ).ne', (gauge_pos (1 - c) σ).ne']

theorem predecessor (ht : Checked) {D : ℝ} (hD : 8 ≤ D) (c : Fin 2) {d : ℕ} (hd : d ≤ 4)
    {A : Type*} [DecidableEq A] (P : Finset A) (σ : A → WickSpin)
    (hσ : ∀ v ∈ P, σ v ∈ wickSpinStates)
    (hp : 0 < P.card) (hp₂ : P.card ≤ 2) (hp₃ : P.card ≤ d) :
    (∑ τ ∈ wickSpinStates, site c d τ * ∏ v ∈ P, edge D (1 - c, σ v) (c, τ)) ≤
      tariff c d P.card := by
  by_cases h : P.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    simpa using normalized ht hD c hd (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by omega) (hσ v (by simp))
  refine CheckerboardGauge.predecessor_bound (site c d) (fun a b ↦ edge D (1 - c, a) (c, b))
    (tariff c d) (site_nonneg c d) ?_ P σ hσ hp hp₂
  intro t hτ i hi
  exact normalized ht hD c hd hi (by omega) hτ

theorem root (d : ℕ) (τ : WickSpin) : site 0 d τ ≤ base 0 d := by
  obtain ⟨_, h₁, h₂⟩ := boundary_bounds 0 τ
  have hb : 0 ≤ boundary τ := by unfold boundary; positivity
  have hg := gauge_pos 0 τ
  have h : gauge 0 τ ^ d * boundary τ ^ (4 - d) ≤ 1 := by
    refine le_trans (mul_le_mul (pow_le_one₀ hg.le h₂) (pow_le_one₀ hb (h₁.trans h₂))
      (pow_nonneg hb _) zero_le_one) ?_
    exact (one_mul _).le
  simpa [site, rank] using h.trans (root_base d)

end PEPSProofs.ReadoutBorn.CheckerboardEight
