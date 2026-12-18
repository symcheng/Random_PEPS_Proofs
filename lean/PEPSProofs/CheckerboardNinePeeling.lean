import PEPSProofs.CheckerboardNineGauge
import PEPSProofs.CheckerboardGaugeRows

/-! The two physical ranks in the D = 9 rooted order of ext:thm:directprofiles.
The marked root is measured. Its fixed spin pays no predecessor discount. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def edge (d : ℝ) (σ τ : WickSpin) : ℝ :=
  wickSpinEdgeWeight d σ τ / (gauge σ * gauge τ)

def site (r : ℕ) (τ : WickSpin) : ℝ :=
  gauge τ ^ 4 * (r : ℝ)⁻¹ ^ wickSpinLength τ

def ratio : ℝ := price 1 / price 2

theorem gauge_lower (σ : WickSpin) : 1 / 4 ≤ gauge σ := by
  unfold gauge numerator
  split_ifs <;> norm_num

theorem gauge_pos (σ : WickSpin) : 0 < gauge σ :=
  lt_of_lt_of_le (by norm_num) (gauge_lower σ)

theorem ratio_bounds : 0 < ratio ∧ ratio ≤ 1 ∧ 1 ≤ price 2 * ratio := by
  norm_num [ratio, price, rowNumerator]

theorem normalized {d : ℝ} (hd : 9 ≤ d) {r : ℕ} (hr : r = 1 ∨ r = 2)
    {σ : WickSpin} (hσ : σ ∈ wickSpinStates) {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∑ τ ∈ wickSpinStates, site r τ * edge d σ τ ^ i) ≤
      price 2 * physical r ^ 2 * ratio ^ (if i = 1 then 1 else 0 : ℕ) := by
  have h := spin_row hd hσ hi hr le_rfl
  rw [mul_assoc, mul_comm (gauge σ ^ i), ← div_le_iff₀ (pow_pos (gauge_pos σ) i)] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [site, edge, div_pow, mul_pow, show gauge τ ^ 4 = gauge τ ^ (4 - i) * gauge τ ^ i by
      rw [← pow_add, show 4 - i + i = 4 by omega]]
    field_simp [(gauge_pos τ).ne', (gauge_pos σ).ne']
  · rcases hi with rfl | rfl <;> norm_num [ratio, price, rowNumerator]
    ring

theorem site_nonneg (r : ℕ) (τ : WickSpin) : 0 ≤ site r τ := by
  unfold site
  positivity

theorem edge_nonneg {d : ℝ} (hd : 0 ≤ d) (σ τ : WickSpin) : 0 ≤ edge d σ τ := by
  exact div_nonneg (wickSpinEdgeWeight_nonneg hd _ _) (mul_pos (gauge_pos σ) (gauge_pos τ)).le

theorem edge_comm (d : ℝ) (σ τ : WickSpin) : edge d σ τ = edge d τ σ := by
  rw [edge, edge, wickSpinEdgeWeight, wickSpinEdgeWeight, wickSpinDistance_comm σ τ, mul_comm]

theorem root {d : ℝ} (hd : 9 ≤ d) {t : WickSpin} (ht : t ∈ wickSpinStates) :
    site 1 t ≤ price 2 * physical 1 ^ 2 * ratio ^ 1 := by
  have h : gauge t ^ 4 ≤ 1 := pow_le_one₀ (gauge_pos t).le (boundary hd ht).2
  simpa [site, physical, rankNumerator] using h.trans ratio_bounds.2.2

variable {V : Type*} [LinearOrder V]

def rank (K : Finset V) (x : V) : ℕ := if x ∈ K then 1 else 2

theorem price_product (S K : Finset V) :
    (∏ x ∈ S, price 2 * physical (rank K x) ^ 2) =
      price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hf : S \ K = S.filter (fun x ↦ x ∉ K) := by ext; simp
  congr 1
  rw [hf, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ K
  · norm_num [rank, h, physical, rankNumerator]
  simp [rank, h]

theorem total (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ} (hd : 9 ≤ d)
    {S K : Finset V} {v : V} (hv : v ∈ K) {k : ℕ} (hp : RootedPeeling G v S k)
    {t : WickSpin} (ht : t ∈ wickSpinStates) :
    supportSpinSum G (rootedWickChoices v t) (edge d) (fun x ↦ site (rank K x)) S ≤
      price 2 ^ S.card * (physical 2 ^ 2) ^ (S \ K).card * ratio ^ (k + 1) := by
  rw [← price_product]
  refine CheckerboardGauge.total_bound_by_site G 1 hp ht (fun x ↦ site (rank K x))
    (edge d) (fun x ↦ price 2 * physical (rank K x) ^ 2) ratio
    (fun _ ↦ site_nonneg _) (edge_nonneg (by linarith)) (edge_comm d)
    (fun _ ↦ mul_nonneg (by norm_num [price, rowNumerator]) (sq_nonneg _))
    ratio_bounds.1.le ?_ ?_
  · simpa only [rank, ite_eq_left hv] using root hd ht
  intro x
  have hr : rank K x = 1 ∨ rank K x = 2 := by unfold rank; split <;> simp
  exact CheckerboardGauge.predecessor_bound (site (rank K x)) (edge d)
    (fun i ↦ price 2 * physical (rank K x) ^ 2 * ratio ^ (if i = 1 then 1 else 0 : ℕ))
    (site_nonneg _) (fun {_} hσ {_} hi ↦ normalized hd hr hσ hi)

end PEPSProofs.ReadoutBorn.CheckerboardNine
