import PEPSProofs.ReadoutWickPeeling

/-! Four-replica gauge for the independent-set estimate in
ext:thm:directprofiles. We extract the physical factor separately.
The gauge is 1 on transpositions and 1/2 on the other allowed spins. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

namespace CheckerboardGauge

private def twiceGauge (σ : WickSpin) : ℕ := if wickSpinLength σ = 1 then 2 else 1

def gauge (σ : WickSpin) : ℝ := (twiceGauge σ : ℝ) / 2

theorem gauge_bounds (σ : WickSpin) : 1 / 2 ≤ gauge σ ∧ gauge σ ≤ 1 := by
  unfold gauge twiceGauge
  split <;> norm_num

theorem boundary {d : ℝ} (hd : 2 ≤ d) {σ : WickSpin} (hmem : σ ∈ wickSpinStates) :
    d⁻¹ ^ (wickSpinLength σ - 1) ≤ gauge σ := by
  unfold gauge twiceGauge
  split
  · simp only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  next h =>
    have hσ := wickSpinLength_pos_of_mem σ hmem
    refine (pow_le_pow_of_le_one (by positivity : 0 ≤ d⁻¹)
        (inv_le_one_of_one_le₀ (by linarith)) (show 1 ≤ wickSpinLength σ - 1 by omega)).trans ?_
    rw [pow_one, Nat.cast_one, one_div]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hd)

private def coefficient (i : ℕ) (σ : WickSpin) (j : ℕ) : ℕ :=
  ∑ τ ∈ wickSpinStates with wickSpinDistance σ τ = j, twiceGauge τ ^ (4 - i)

private def row (i : ℕ) (σ : WickSpin) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (twiceGauge σ, coefficient i σ 0, coefficient i σ 1, coefficient i σ 2, coefficient i σ 3)

/-- Group the 21 spins by their distances from the predecessor. -/
private theorem one_cases : ∀ σ ∈ wickSpinStates, row 1 σ ∈
    [(1, 1, 4, 10, 34), (1, 1, 6, 37, 5), (1, 1, 19, 10, 19),
     (1, 1, 20, 10, 18), (2, 8, 5, 30, 6)] := by
  decide +kernel

private theorem two_cases : ∀ σ ∈ wickSpinStates, row 2 σ ∈
    [(1, 1, 4, 10, 18), (1, 1, 6, 21, 5), (1, 1, 11, 10, 11),
     (1, 1, 12, 10, 10), (2, 4, 5, 18, 6)] := by
  decide +kernel

private def poly (t : ℝ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (r.2.1 : ℝ) + r.2.2.1 * t + r.2.2.2.1 * t ^ 2 + r.2.2.2.2 * t ^ 3

def weightedRow (d : ℝ) (i : ℕ) (σ : WickSpin) : ℝ :=
  ∑ τ ∈ wickSpinStates, gauge τ ^ (4 - i) * wickSpinEdgeWeight d σ τ ^ i

private theorem weightedRow_eq (d : ℝ) (i : ℕ) (σ : WickSpin) :
    weightedRow d i σ = poly (d⁻¹ ^ i) (row i σ) / 2 ^ (4 - i) := by
  have hmaps : ∀ τ ∈ wickSpinStates, wickSpinDistance σ τ ∈ Finset.range 4 :=
    fun τ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (wickSpinDistance_le_three σ τ))
  have he (τ : WickSpin) : gauge τ ^ (4 - i) * wickSpinEdgeWeight d σ τ ^ i =
      ((twiceGauge τ : ℝ) ^ (4 - i) * (d⁻¹ ^ i) ^ wickSpinDistance σ τ) / 2 ^ (4 - i) := by
    rw [gauge, div_pow, wickSpinEdgeWeight, ← pow_mul, ← pow_mul, Nat.mul_comm i]
    ring
  unfold weightedRow
  simp_rw [he]
  rw [← Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hf (j : ℕ) : (∑ τ ∈ wickSpinStates with wickSpinDistance σ τ = j,
      (twiceGauge τ : ℝ) ^ (4 - i) * (d⁻¹ ^ i) ^ wickSpinDistance σ τ) =
      (coefficient i σ j : ℝ) * (d⁻¹ ^ i) ^ j := by
    rw [coefficient, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Nat.cast_pow, (Finset.mem_filter.mp hτ).2]
  simp_rw [hf]
  simp [poly, row, Finset.sum_range_succ]

def single (t : ℝ) : ℝ := 1 + (5 * t + 30 * t ^ 2 + 6 * t ^ 3) / 8

def pair (t : ℝ) : ℝ := 1 + 12 * t ^ 2 + 10 * t ^ 4 + 10 * t ^ 6

/-- Use the larger normalized row price regardless of the predecessor count. -/
def charge (d : ℝ) : ℝ := max (single d⁻¹) (pair d⁻¹)

theorem one_le {d : ℝ} (hd : 6 ≤ d) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    weightedRow d 1 σ ≤ single d⁻¹ * gauge σ := by
  let t := d⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht₁ : 6 * t ≤ 1 := mul_inv_le_one_of_le₀ hd (by positivity)
  have ht₂ : 6 * t ^ 2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ ht]
  have ht₃ : 6 * t ^ 3 ≤ t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right ht₁ (sq_nonneg t)]
  rw [weightedRow_eq, pow_one]
  change poly t (row 1 σ) / 2 ^ (4 - 1 : ℕ) ≤ single t * (((row 1 σ).1 : ℝ) / 2)
  have h := one_cases σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num [poly, single] <;>
    linarith only [ht, ht₁, ht₂, ht₃, sq_nonneg t, pow_nonneg ht 3]

theorem two_le {d : ℝ} (hd : 6 ≤ d) {σ : WickSpin} (hσ : σ ∈ wickSpinStates) :
    weightedRow d 2 σ ≤ charge d * gauge σ ^ 2 := by
  let t := d⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht₁ : 6 * t ≤ 1 := mul_inv_le_one_of_le₀ hd (by positivity)
  have ht₂ : 36 * t ^ 2 ≤ 1 := by nlinarith only [ht₁, ht]
  have ht₄ : 36 * t ^ 4 ≤ t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right ht₂ (sq_nonneg t)]
  have ht₆ : 36 * t ^ 6 ≤ t ^ 4 := by nlinarith only [mul_le_mul_of_nonneg_right ht₂ (pow_nonneg ht 4)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (single d⁻¹) (pair d⁻¹)) (sq_nonneg _))
  rw [weightedRow_eq]
  change poly (t ^ 2) (row 2 σ) / 2 ^ (4 - 2 : ℕ) ≤ pair t * (((row 2 σ).1 : ℝ) / 2) ^ 2
  have h := two_cases σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num [poly, pair] <;>
    linarith only [ht₂, ht₄, ht₆, sq_nonneg t, pow_nonneg ht 4, pow_nonneg ht 6]

theorem charge_ge_one {d : ℝ} (hd : 0 < d) : 1 ≤ charge d := by
  refine le_trans ?_ (le_max_left (single d⁻¹) _)
  exact le_add_of_nonneg_right (by positivity)

theorem charge_antitone {d e : ℝ} (hd : 0 < d) (he : d ≤ e) :
    charge e ≤ charge d := by
  have hinv := inv_anti₀ hd he
  have he₀ : 0 < e := hd.trans_le he
  unfold charge single pair
  gcongr

def edge (d : ℝ) (σ τ : WickSpin) : ℝ :=
  wickSpinEdgeWeight d σ τ / (gauge σ * gauge τ)

theorem gauge_pos (σ : WickSpin) : 0 < gauge σ :=
  lt_of_lt_of_le (by norm_num) (gauge_bounds σ).1

/-- R discounts a one-predecessor row. The fixed root pays for the
two extra powers needed when converting the count to half the perimeter. -/
structure Discount (d R : ℝ) : Prop where
  pos : 0 < R
  le_one : R ≤ 1
  root : 1 ≤ charge d * R ^ 2
  row_le : single d⁻¹ ≤ charge d * R

theorem Discount.unit {d : ℝ} (hd : 0 < d) : Discount d 1 := by
  refine ⟨zero_lt_one, le_rfl, ?_, ?_⟩
  · simpa only [one_pow, mul_one] using charge_ge_one hd
  · rw [mul_one]
    exact le_max_left _ _

theorem normalized {d : ℝ} (hd : 6 ≤ d) {σ : WickSpin} {R : ℝ} (hR : Discount d R)
    (hσ : σ ∈ wickSpinStates)
    {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∑ τ ∈ wickSpinStates, gauge τ ^ 4 * edge d σ τ ^ i) ≤
      charge d * R ^ (if i = 1 then 1 else 0 : ℕ) := by
  have hrow : weightedRow d i σ ≤ charge d * R ^ (if i = 1 then 1 else 0 : ℕ) * gauge σ ^ i := by
    rcases hi with rfl | rfl
    · simpa only [↓reduceIte, pow_one] using
        (one_le hd hσ).trans (mul_le_mul_of_nonneg_right hR.row_le (gauge_pos σ).le)
    simpa using two_le hd hσ
  rw [← div_le_iff₀ (pow_pos (gauge_pos σ) i)] at hrow
  refine le_trans (le_of_eq ?_) hrow
  rw [weightedRow, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [edge, div_pow, mul_pow, show gauge τ ^ 4 = gauge τ ^ (4 - i) * gauge τ ^ i by
    rw [← pow_add, show 4 - i + i = 4 by omega]]
  field_simp [(gauge_pos τ).ne', (gauge_pos σ).ne']

/-- For distinct predecessors, the quadratic mean gives the same cap as
for equal ones. No assumption on the relative permutations is needed. -/
theorem predecessor_bound {A : Type*} [DecidableEq A]
    (w : WickSpin → ℝ) (E : WickSpin → WickSpin → ℝ) (κ : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hrow : ∀ {t}, t ∈ wickSpinStates → ∀ {i : ℕ}, i = 1 ∨ i = 2 →
      (∑ τ ∈ wickSpinStates, w τ * E t τ ^ i) ≤ κ i)
    (P : Finset A) (σ : A → WickSpin) (hσ : ∀ x ∈ P, σ x ∈ wickSpinStates)
    (hpos : 0 < P.card) (hle : P.card ≤ 2) :
    (∑ τ ∈ wickSpinStates, w τ * ∏ x ∈ P, E (σ x) τ) ≤ κ P.card := by
  by_cases hone : P.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hone
    simpa using hrow (hσ x (by simp)) (Or.inl rfl : 1 = 1 ∨ 1 = 2)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show P.card = 2 by omega)
  have hx := hrow (hσ x (by simp)) (Or.inr rfl : 2 = 1 ∨ 2 = 2)
  have hy := hrow (hσ y (by simp)) (Or.inr rfl : 2 = 1 ∨ 2 = 2)
  rw [Finset.card_pair hxy]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul (κ 2)]
  refine le_trans ?_ (add_le_add hx hy)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  rw [Finset.prod_pair hxy]
  linarith only [mul_nonneg (hw τ)
    (sq_nonneg (E (σ x) τ - E (σ y) τ))]

theorem predecessor {A : Type*} [DecidableEq A] {d : ℝ} (hd : 6 ≤ d)
    {R : ℝ} (hR : Discount d R) (P : Finset A) (σ : A → WickSpin) (hσ : ∀ x ∈ P, σ x ∈ wickSpinStates)
    (hpos : 0 < P.card) (hle : P.card ≤ 2) :
    (∑ τ ∈ wickSpinStates, gauge τ ^ 4 * ∏ x ∈ P, edge d (σ x) τ) ≤
      charge d * R ^ (if P.card = 1 then 1 else 0 : ℕ) := by
  exact predecessor_bound (fun τ ↦ gauge τ ^ 4) (edge d) (fun i ↦ charge d * R ^ (if i = 1 then 1 else 0 : ℕ))
    (fun τ ↦ pow_nonneg (gauge_pos τ).le 4)
    (fun {_} hτ {_} hi ↦ normalized hd hR hτ hi) P σ hσ hpos hle

theorem edge_comm (d : ℝ) (σ τ : WickSpin) : edge d σ τ = edge d τ σ := by
  rw [edge, edge, wickSpinEdgeWeight, wickSpinEdgeWeight, wickSpinDistance_comm σ τ, mul_comm]

theorem edge_nonneg {d : ℝ} (hd : 0 ≤ d) (σ τ : WickSpin) : 0 ≤ edge d σ τ := by
  exact div_nonneg (wickSpinEdgeWeight_nonneg hd _ _) (mul_pos (gauge_pos σ) (gauge_pos τ)).le

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def total (d : ℝ) (S : Finset V) (r : V) (t : WickSpin) : ℝ :=
  supportSpinSum G (rootedWickChoices r t) (edge d) (fun _ τ ↦ gauge τ ^ 4) S

/-- The physical row count and its price may vary with the site.
The same peeling order controls any such assignment, with one factor
of R per vertex that has exactly one predecessor. -/
theorem total_bound_by_site (offset : ℕ) {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling G r S k)
    {t : WickSpin} (ht : t ∈ wickSpinStates)
    (w : V → WickSpin → ℝ) (E : WickSpin → WickSpin → ℝ) (B : V → ℝ) (R : ℝ)
    (hw : ∀ x τ, 0 ≤ w x τ) (he : ∀ σ τ, 0 ≤ E σ τ) (hs : ∀ σ τ, E σ τ = E τ σ)
    (hb : ∀ x, 0 ≤ B x) (hr : 0 ≤ R) (hroot : w r t ≤ B r * R ^ offset)
    (bound : ∀ v (P : Finset V) (σ : V → WickSpin), (∀ x ∈ P, σ x ∈ wickSpinStates) →
      0 < P.card → P.card ≤ 2 →
      (∑ τ ∈ wickSpinStates, w v τ * ∏ x ∈ P, E (σ x) τ) ≤
        B v * R ^ (if P.card = 1 then 1 else 0 : ℕ)) :
    supportSpinSum G (rootedWickChoices r t) E w S ≤ (∏ x ∈ S, B x) * R ^ (k + offset) := by
  have hInsert (T : Finset V) {v : V} (hv : v ∉ T) :=
    supportSpinSum_insert G (rootedWickChoices r t) E hs w T hv
  induction hp with
  | root =>
    rw [show ({r} : Finset V) = insert r ∅ by simp, hInsert ∅ (by simp)]
    simpa [rootedWickChoices, supportEdgeProduct] using hroot
  | @append T a v hp hv hpos hle ih =>
    have hvr : v ≠ r := fun e ↦ hv (e.symm ▸ (rootedPeeling_root_card G hp).1)
    rw [Finset.prod_insert hv, mul_comm (B v), Nat.add_right_comm _ _ offset, pow_add, mul_mul_mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (mul_nonneg (hb v) (pow_nonneg hr _)))
    rw [hInsert T hv, supportSpinSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left ?_ ?_
    · rw [show rootedWickChoices r t v = wickSpinStates by simp [rootedWickChoices, hvr]]
      apply bound v _ _ _ hpos hle
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hmem := Finset.mem_pi.mp hσ x hxT
      rw [spinAt, dite_eq_left hxT]
      by_cases h : x = r
      · simp only [rootedWickChoices, ite_eq_left h, Finset.mem_singleton] at hmem
        exact hmem.symm ▸ ht
      simpa only [rootedWickChoices, ite_eq_right h] using hmem
    · exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ hw x _)
        (supportEdgeProduct_nonneg G _ T fun _ _ _ _ ↦ he _ _)

/-- Charge each site a base factor and each one-predecessor
extension one extra factor. The root spin is fixed. -/
theorem total_bound_offset (offset : ℕ) {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling G r S k)
    {t : WickSpin} (ht : t ∈ wickSpinStates)
    (w : WickSpin → ℝ) (E : WickSpin → WickSpin → ℝ) (B R : ℝ)
    (hw : ∀ τ, 0 ≤ w τ) (he : ∀ σ τ, 0 ≤ E σ τ) (hs : ∀ σ τ, E σ τ = E τ σ)
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hroot : w t ≤ B * R ^ offset)
    (bound : ∀ (P : Finset V) (σ : V → WickSpin), (∀ x ∈ P, σ x ∈ wickSpinStates) →
      0 < P.card → P.card ≤ 2 →
      (∑ τ ∈ wickSpinStates, w τ * ∏ x ∈ P, E (σ x) τ) ≤
        B * R ^ (if P.card = 1 then 1 else 0 : ℕ)) :
    supportSpinSum G (rootedWickChoices r t) E (fun _ ↦ w) S ≤ B ^ S.card * R ^ (k + offset) := by
  simpa only [Finset.prod_const] using total_bound_by_site G offset hp ht
    (fun _ ↦ w) E (fun _ ↦ B) R (fun _ ↦ hw) he hs (fun _ ↦ hb) hr hroot (fun _ ↦ bound)

theorem total_bound {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling G r S k)
    {t : WickSpin} (ht : t ∈ wickSpinStates)
    (w : WickSpin → ℝ) (E : WickSpin → WickSpin → ℝ) (B R : ℝ)
    (hw : ∀ τ, 0 ≤ w τ) (he : ∀ σ τ, 0 ≤ E σ τ) (hs : ∀ σ τ, E σ τ = E τ σ)
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hroot : w t ≤ B)
    (bound : ∀ (P : Finset V) (σ : V → WickSpin), (∀ x ∈ P, σ x ∈ wickSpinStates) →
      0 < P.card → P.card ≤ 2 →
      (∑ τ ∈ wickSpinStates, w τ * ∏ x ∈ P, E (σ x) τ) ≤
        B * R ^ (if P.card = 1 then 1 else 0 : ℕ)) :
    supportSpinSum G (rootedWickChoices r t) E (fun _ ↦ w) S ≤ B ^ S.card * R ^ k := by
  simpa only [Nat.add_zero] using total_bound_offset G 0 hp ht w E B R hw he hs hb hr
    (by simpa only [pow_zero, mul_one] using hroot) bound

/-- The root spin is fixed by the two-hole orientation, so there is
no sum over its 21 possible states in the prefactor. -/
theorem total_le {r : V} {S : Finset V} {k : ℕ} (hp : RootedPeeling G r S k)
    {d : ℝ} (hd : 6 ≤ d) {R : ℝ} (hR : Discount d R) {t : WickSpin} (ht : t ∈ wickSpinStates) :
    total G d S r t ≤ charge d ^ S.card * R ^ (k + 2) := by
  have hc := charge_ge_one (by linarith : 0 < d)
  have h := total_bound_offset G 2 hp ht (fun τ ↦ gauge τ ^ 4) (edge d) (charge d) R
    (fun τ ↦ pow_nonneg (gauge_pos τ).le 4) (edge_nonneg (by linarith)) (edge_comm d)
    (zero_le_one.trans hc) hR.pos.le
    ((pow_le_one₀ (gauge_pos t).le (gauge_bounds t).2 (n := 4)).trans hR.root)
    (fun P σ hσ hp hle ↦ predecessor hd hR P σ hσ hp hle)
  simpa [total] using h

end CheckerboardGauge

end PEPSProofs.ReadoutBorn
