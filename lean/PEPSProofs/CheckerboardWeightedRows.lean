import PEPSProofs.CheckerboardGaugeRows

/-! Three rational gauges for the four-copy spin sum. Compute each row only
at its smallest bond dimension and use monotonicity on internal edges. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

inductive CheckerboardWeighted
  | seven
  | ten
  | thirteen

namespace CheckerboardWeighted

variable (c : CheckerboardWeighted)

def dim : ℕ := match c with | .seven => 7 | .ten => 10 | .thirteen => 13
def minRows : ℕ := match c with | .seven => 3 | .ten => 2 | .thirteen => 2

private def first : ℕ := match c with | .seven => 2720 | .ten => 2619 | .thirteen => 2561
private def second : ℕ := match c with | .seven => 2720 | .ten => 2514 | .thirteen => 2505

def bulk : ℝ := c.second / 2500
def ratio : ℝ := c.first / (c.second : ℝ)

private def numerator (σ : WickSpin) : ℕ :=
  if wickSpinLength σ = 1 then 16 else match c with | .seven => 5 | .ten => 5 | .thirteen => 4

private def inverseGauge (σ : WickSpin) : ℕ :=
  if wickSpinLength σ = 1 then 5 else match c with | .seven => 16 | .ten => 16 | .thirteen => 20

def long : ℕ := match c with | .seven => 49 | .ten => 54 | .thirteen => 54

private def edgeNumerator (σ τ : WickSpin) : ℕ :=
  if wickSpinLength σ = 1 ∨ wickSpinLength τ = 1 then 63 else c.long

def gauge (σ : WickSpin) : ℝ := (c.numerator σ : ℝ) / 16

def discount (σ τ : WickSpin) : ℝ := (c.edgeNumerator σ τ : ℝ) / 63

def edge (D : ℕ) (σ τ : WickSpin) : ℝ :=
  wickSpinEdgeWeight D σ τ / (c.gauge σ * c.gauge τ) * c.discount σ τ

theorem gauge_bounds (σ : WickSpin) : 1 / 4 ≤ c.gauge σ ∧ c.gauge σ ≤ 1 := by
  unfold gauge numerator
  split <;> cases c <;> norm_num

theorem gauge_pos (σ : WickSpin) : 0 < c.gauge σ := by
  exact lt_of_lt_of_le (by norm_num) (c.gauge_bounds σ).1

theorem discount_bounds (σ τ : WickSpin) :
    (c.long : ℝ) / 63 ≤ c.discount σ τ ∧ c.discount σ τ ≤ 1 := by
  unfold discount edgeNumerator
  split <;> cases c <;> norm_num [long]

theorem discount_eq_one {σ τ : WickSpin} (h : wickSpinLength σ = 1 ∨ wickSpinLength τ = 1) :
    c.discount σ τ = 1 := by
  norm_num [discount, edgeNumerator, h]

theorem edge_nonneg (D : ℕ) (σ τ : WickSpin) : 0 ≤ c.edge D σ τ := by
  exact mul_nonneg (div_nonneg (wickSpinEdgeWeight_nonneg (by positivity) _ _)
    (mul_pos (c.gauge_pos _) (c.gauge_pos _)).le) (le_trans (by positivity) (c.discount_bounds _ _).1)

theorem edge_comm (D : ℕ) (σ τ : WickSpin) : c.edge D σ τ = c.edge D τ σ := by
  rw [edge, edge, wickSpinEdgeWeight, wickSpinEdgeWeight, wickSpinDistance_comm σ τ,
    mul_comm (c.gauge σ), discount, discount, edgeNumerator, edgeNumerator]
  simp only [or_comm]

private def scale (σ τ : WickSpin) : ℕ :=
  c.dim ^ (3 - wickSpinDistance σ τ) * c.inverseGauge σ * c.inverseGauge τ * c.edgeNumerator σ τ

private theorem inverse_gauge (σ : WickSpin) : (c.inverseGauge σ : ℝ) = 5 * (c.gauge σ)⁻¹ := by
  unfold gauge numerator inverseGauge
  split <;> cases c <;> norm_num

private theorem edge_eq (σ τ : WickSpin) :
    c.edge c.dim σ τ = (c.scale σ τ : ℝ) / (25 * 63 * (c.dim : ℝ) ^ 3) := by
  unfold edge wickSpinEdgeWeight discount scale
  push_cast
  rw [inverse_gauge, inverse_gauge, div_eq_mul_inv, mul_inv_rev]
  have h := wickSpinDistance_le_three σ τ
  have hd : (0 : ℝ) < c.dim := by cases c <;> norm_num [dim]
  interval_cases wickSpinDistance σ τ <;> norm_num <;> field_simp <;> ring

private def row (σ : WickSpin) (i : ℕ) :=
  ∑ τ ∈ wickSpinStates, c.numerator τ ^ 4 * c.scale σ τ ^ i

private def denom (i : ℕ) : ℕ := 16 ^ 4 * (25 * 63 * c.dim ^ 3) ^ i

private theorem row_eq (σ : WickSpin) (i : ℕ) :
    (∑ τ ∈ wickSpinStates, c.gauge τ ^ 4 * c.edge c.dim σ τ ^ i) =
      (c.row σ i : ℝ) / c.denom i := by
  unfold row denom
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [edge_eq, gauge]
  push_cast
  rw [div_pow, div_pow, div_mul_div_comm]
  norm_num

theorem edge_le {D : ℕ} (hd : c.dim ≤ D) (σ τ : WickSpin) :
    c.edge D σ τ ≤ c.edge c.dim σ τ := by
  have h : (0 : ℝ) < c.dim := by cases c <;> norm_num [dim]
  apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) (c.discount_bounds _ _).1)
  apply div_le_div_of_nonneg_right _ (mul_pos (c.gauge_pos _) (c.gauge_pos _)).le
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h (by exact_mod_cast hd)) _

/-- Integer row checks for all three reference dimensions and 21 allowed spins. -/
theorem rows : ∀ σ ∈ wickSpinStates,
    2500 * c.row σ 1 ≤ c.first * c.denom 1 ∧ 2500 * c.row σ 2 ≤ c.second * c.denom 2 := by
  cases c <;> decide +kernel

theorem normalized {D : ℕ} (hd : c.dim ≤ D) {σ : WickSpin}
    (hσ : σ ∈ wickSpinStates) {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∑ τ ∈ wickSpinStates, c.gauge τ ^ 4 * c.edge D σ τ ^ i) ≤
      c.bulk * c.ratio ^ (if i = 1 then 1 else 0 : ℕ) := by
  refine le_trans (b := ∑ τ ∈ wickSpinStates, c.gauge τ ^ 4 * c.edge c.dim σ τ ^ i)
    (Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (c.edge_nonneg _ _ _) (c.edge_le hd σ τ) i) (by positivity)) ?_
  have hp : 0 < c.dim := by cases c <;> decide
  rw [row_eq, div_le_iff₀ (show (0 : ℝ) < c.denom i by unfold denom; positivity)]
  have aux (m n u : ℕ) (h : 2500 * m ≤ u * n) :
      (m : ℝ) ≤ ((u : ℝ) / 2500) * n := by
    have hm : 2500 * (m : ℝ) ≤ (u : ℝ) * n := by exact_mod_cast h
    linarith only [hm]
  rcases hi with rfl | rfl
  · exact (aux _ _ _ (c.rows σ hσ).1).trans_eq
      (congrArg (fun x : ℝ ↦ x * (c.denom 1 : ℝ))
        (by cases c <;> norm_num [bulk, ratio, first, second]))
  exact (aux _ _ _ (c.rows σ hσ).2).trans_eq
    (congrArg (fun x : ℝ ↦ x * (c.denom 2 : ℝ)) (by simp [bulk]))

theorem prices : 1 ≤ c.bulk ∧ 1 ≤ c.ratio := by
  cases c <;> norm_num [bulk, ratio, first, second]

/-- Two different predecessors use the same quadratic-mean estimate. -/
theorem total_le {D : ℕ} (hd : c.dim ≤ D) {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {S : Finset V} {k : ℕ}
    (hp : RootedPeeling G r S k) {t : WickSpin} (ht : t ∈ wickSpinStates) :
    supportSpinSum G (rootedWickChoices r t) (c.edge D) (fun _ τ ↦ c.gauge τ ^ 4) S ≤
      c.bulk ^ S.card * c.ratio ^ k := by
  refine CheckerboardGauge.total_bound G hp ht (fun τ ↦ c.gauge τ ^ 4) (c.edge D) c.bulk c.ratio
    (fun τ ↦ pow_nonneg (c.gauge_pos τ).le _) (c.edge_nonneg D) (c.edge_comm D)
    (zero_le_one.trans c.prices.1) (zero_le_one.trans c.prices.2)
    ((pow_le_one₀ (c.gauge_pos t).le (c.gauge_bounds t).2).trans c.prices.1) ?_
  exact CheckerboardGauge.predecessor_bound (fun τ ↦ c.gauge τ ^ 4) (c.edge D)
    (fun i ↦ c.bulk * c.ratio ^ (if i = 1 then 1 else 0 : ℕ))
    (fun τ ↦ pow_nonneg (c.gauge_pos τ).le _) (fun {_} hσ {_} hi ↦ c.normalized hd hσ hi)

theorem crossing {D : ℕ} (hd : c.dim ≤ D) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    wickSpinEdgeWeight D σ 1 ≤ (D : ℝ)⁻¹ * c.gauge σ := by
  have hD : (4 : ℝ) ≤ D := by
    exact_mod_cast le_trans (by cases c <;> decide : 4 ≤ c.dim) hd
  have h : (1 : ℝ) ≤ D := le_trans (by norm_num) hD
  have hlen := wickSpinLength_pos_of_mem σ hσ
  by_cases hs : wickSpinLength σ = 1
  · simpa [gauge, numerator, hs] using wickSpinBoundaryWeight_le h hlen
  refine (wickSpinBoundaryWeight_le_of_length h (show 2 ≤ wickSpinLength σ by omega)).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4) hD).trans (by simpa [one_div] using (c.gauge_bounds σ).1)

end CheckerboardWeighted

end PEPSProofs.ReadoutBorn
