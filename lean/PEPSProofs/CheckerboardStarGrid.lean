import PEPSProofs.CheckerboardStarTariffs
import Mathlib.Analysis.Real.Sqrt

/-! Sound integer lattice operations for the finite checkerboard-star
continuations. Each operation preserves an upper bound in real arithmetic. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open scoped BigOperators

noncomputable section

/-- Interpret a checker grid cell as a nonnegative real charge. -/
def realGrid (n : ℕ) : ℝ := (n : ℝ) / (grid : ℝ)

theorem realGrid_nonneg (n : ℕ) : 0 ≤ realGrid n := by
  unfold realGrid grid
  positivity

theorem realGrid_mono : Monotone realGrid := by
  intro a b hab
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by unfold grid; positivity)

theorem realGrid_add (a b : ℕ) : realGrid (a + b) = realGrid a + realGrid b := by
  simp only [realGrid, Nat.cast_add, add_div]

theorem realGrid_roundUp_ge (x : ℚ) : (x : ℝ) ≤ realGrid (roundUp x) := by
  simpa only [realGrid, gridValue, Rat.cast_div, Rat.cast_natCast] using
    (show (x : ℝ) ≤ (gridValue (roundUp x) : ℝ) by exact_mod_cast le_gridValue_roundUp x)

/-- A checked grid price strictly below the rounded-down terminal charge
proves the strict inequality for the real price. -/
theorem realGrid_lt_of_lt_roundDown (x : ℚ) (hx : 0 ≤ x) {n : ℕ}
    (hn : n < roundDown x) : realGrid n < (x : ℝ) := by
  have hDown : realGrid (roundDown x) ≤ (x : ℝ) := by
    simpa only [realGrid, gridValue, Rat.cast_div, Rat.cast_natCast] using
      (show (gridValue (roundDown x) : ℝ) ≤ (x : ℝ) by exact_mod_cast gridValue_roundDown_le hx)
  have hGrid : (0 : ℝ) < grid := by unfold grid; positivity
  exact (div_lt_div_of_pos_right (by exact_mod_cast hn) hGrid).trans_le hDown

end

/-- Integer division rounded up, with the denominator always positive at a
certified deletion. The remainder form matches the published checker. -/
def divUpper (x y : ℕ) : ℕ := x / y + if x % y = 0 then 0 else 1

/-- Integer square root rounded towards the larger cell. -/
def sqrtUpper (x : ℕ) : ℕ := let r := x.sqrt; if r * r < x then r + 1 else r

theorem le_divUpper_mul (x y : ℕ) (hy : 0 < y) : x ≤ divUpper x y * y := by
  unfold divUpper
  have h := Nat.mod_add_div x y
  have hlt := Nat.mod_lt x hy
  rw [mul_comm y] at h
  split <;> rename_i hz
  · rw [hz, zero_add] at h
    simpa only [Nat.add_zero] using h.ge
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem le_sqrtUpper_sq (x : ℕ) : x ≤ sqrtUpper x ^ 2 := by
  simp only [sqrtUpper]
  split <;> rename_i hx
  · simpa only [pow_two, Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt x).le
  · simpa only [pow_two] using le_of_not_gt hx

/-- Product and geometric mean of two grid cells, rounded upwards. -/
def mulUpper (a b : ℕ) : ℕ := divUpper (a * b) grid
def geomUpper (a b : ℕ) : ℕ := sqrtUpper (a * b)

theorem realGrid_div_le (x y : ℕ) (hy : 0 < y) : realGrid x / y ≤ realGrid (divUpper x y) := by
  have hg : 0 < (grid : ℝ) := by unfold grid; positivity
  have hY : 0 < (y : ℝ) := by exact_mod_cast hy
  have hi : (x : ℝ) ≤ (divUpper x y : ℝ) * (y : ℝ) := by exact_mod_cast le_divUpper_mul x y hy
  have h₁ := div_le_div_of_nonneg_right hi hg.le
  apply (div_le_iff₀ hY).mpr
  simpa only [realGrid, mul_div_right_comm] using h₁

theorem realGrid_mul_le (a b : ℕ) :
    realGrid a * realGrid b ≤ realGrid (mulUpper a b) := by
  have hg : 0 < (grid : ℝ) := by unfold grid; positivity
  have h := realGrid_div_le (a * b) grid (by unfold grid; positivity)
  have he : realGrid a * realGrid b = realGrid (a * b) / grid := by
    simp only [realGrid, Nat.cast_mul]
    rw [div_mul_div_comm, div_div]
  exact he.trans_le h

theorem realGrid_sqrt_mul_le (a b : ℕ) :
    Real.sqrt (realGrid a * realGrid b) ≤ realGrid (geomUpper a b) := by
  have hg : 0 < (grid : ℝ) := by unfold grid; positivity
  have hNat : ((a * b : ℕ) : ℝ) ≤ (geomUpper a b : ℝ) ^ 2 := by exact_mod_cast le_sqrtUpper_sq (a * b)
  apply Real.sqrt_le_iff.mpr
  refine ⟨realGrid_nonneg _, ?_⟩
  simp only [realGrid, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_mul] using hNat) (sq_nonneg _)

/-- The .995 discount paid for each completed site deletion. -/
def discountUpper (a : ℕ) : ℕ := divUpper (1000 * a) 995

theorem realGrid_discount_le (a : ℕ) :
    realGrid a / (995 / 1000 : ℝ) ≤ realGrid (discountUpper a) := by
  have h := realGrid_div_le (1000 * a) 995 (by decide)
  have he : realGrid a / (995 / 1000 : ℝ) = realGrid (1000 * a) / (995 : ℝ) := by
    simp only [realGrid, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  exact he.trans_le h

/-- The integer charge before the deletion discount. -/
def mixedChargeBase (a b c matrix signal : ℕ) : ℕ :=
  mulUpper a matrix + mulUpper b signal + mulUpper c (geomUpper matrix signal)

def mixedChargeUpper (a b c matrix signal : ℕ) : ℕ :=
  discountUpper (mixedChargeBase a b c matrix signal)

theorem realGrid_mixedChargeBase_le (a b c matrix signal : ℕ) {X Y : ℝ} (hY : 0 ≤ Y)
    (hMatrix : X ≤ realGrid matrix) (hSignal : Y ≤ realGrid signal) :
    realGrid a * X + realGrid b * Y + realGrid c * Real.sqrt (X * Y) ≤
      realGrid (mixedChargeBase a b c matrix signal) := by
  have hA := (mul_le_mul_of_nonneg_left hMatrix (realGrid_nonneg a)).trans (realGrid_mul_le a matrix)
  have hB := (mul_le_mul_of_nonneg_left hSignal (realGrid_nonneg b)).trans (realGrid_mul_le b signal)
  have hRoot := (Real.sqrt_le_sqrt (mul_le_mul hMatrix hSignal hY
    (realGrid_nonneg matrix))).trans (realGrid_sqrt_mul_le matrix signal)
  have hC := (mul_le_mul_of_nonneg_left hRoot (realGrid_nonneg c)).trans
    (realGrid_mul_le c (geomUpper matrix signal))
  have hSum := add_le_add (add_le_add hA hB) hC
  rw [← realGrid_add, ← realGrid_add] at hSum
  exact hSum

theorem realGrid_mixedCharge_le (a b c matrix signal : ℕ) {X Y : ℝ} (hY : 0 ≤ Y)
    (hMatrix : X ≤ realGrid matrix) (hSignal : Y ≤ realGrid signal) :
    (realGrid a * X + realGrid b * Y + realGrid c * Real.sqrt (X * Y)) / (995 / 1000 : ℝ) ≤
      realGrid (mixedChargeUpper a b c matrix signal) :=
  (div_le_div_of_nonneg_right (realGrid_mixedChargeBase_le a b c matrix signal hY hMatrix hSignal)
    (by norm_num)).trans (realGrid_discount_le _)

/-- Round each child after applying its factor `6 ^ (|J| - i)`. -/
def childSumUpper {I : Type*} [Fintype I] (divisor price : I → ℕ) : ℕ :=
  ∑ i, divUpper (price i) (divisor i)

theorem realGrid_childSum_le {I : Type*} [Fintype I] (divisor price : I → ℕ)
    (hDivisor : ∀ i, 0 < divisor i) (x : I → ℝ) (hPrice : ∀ i, x i ≤ realGrid (price i)) :
    (∑ i, x i / (divisor i : ℝ)) ≤ realGrid (childSumUpper divisor price) := by
  have hCast : realGrid (childSumUpper divisor price) = ∑ i, realGrid (divUpper (price i) (divisor i)) := by
    simp only [childSumUpper, realGrid, Nat.cast_sum, Finset.sum_div]
  rw [hCast]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (div_le_div_of_nonneg_right (hPrice i) (Nat.cast_nonneg _)).trans
    (realGrid_div_le (price i) (divisor i) (hDivisor i))

/-- The detached and spectator-free alternatives use a single rounded
coefficient and the same deletion discount. -/
theorem realGrid_linearDeletion_le (a x : ℕ) {A X : ℝ}
    (hA : A ≤ realGrid a) (hX₀ : 0 ≤ X) (hX : X ≤ realGrid x) :
    A * X / (995 / 1000 : ℝ) ≤ realGrid (discountUpper (mulUpper a x)) := by
  have h' := (mul_le_mul hA hX hX₀ (realGrid_nonneg a)).trans (realGrid_mul_le a x)
  exact (div_le_div_of_nonneg_right h' (by norm_num)).trans (realGrid_discount_le _)

/-- An integer deletion row bounds its real charge before discounting,
even with independently chosen upper prices for the two children. -/
theorem realGrid_deletionBase_le {I : Type*} [Fintype I] (divisor matrix scalar : I → ℕ)
    (a b c spectator : ℕ) (hDivisor : ∀ i, 0 < divisor i)
    (v u : I → ℝ) (hV : ∀ i, 0 ≤ v i) (hU : ∀ i, 0 ≤ u i)
    (hMatrix : ∀ i, v i ≤ realGrid (matrix i)) (hScalar : ∀ i, u i ≤ realGrid (scalar i))
    {A B C H : ℝ} (hA : A ≤ realGrid a) (hB : B ≤ realGrid b) (hC : C ≤ realGrid c)
    (hH₀ : 0 ≤ H) (hH : H ≤ realGrid spectator) :
    let V := ∑ i, v i / (divisor i : ℝ)
    let U := H * ∑ i, u i / (divisor i : ℝ)
    A * V + B * U + C * Real.sqrt (V * U) ≤
      realGrid (mixedChargeBase a b c (childSumUpper divisor matrix)
        (mulUpper spectator (childSumUpper divisor scalar))) := by
  intro V U
  have hV₀ : 0 ≤ V :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hV i) (Nat.cast_nonneg _)
  have hS₀ : 0 ≤ ∑ i, u i / (divisor i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hU i) (Nat.cast_nonneg _)
  have hU₀ : 0 ≤ U := mul_nonneg hH₀ hS₀
  have hV' := realGrid_childSum_le divisor matrix hDivisor v hMatrix
  have hS' := realGrid_childSum_le divisor scalar hDivisor u hScalar
  have hU' : U ≤ realGrid (mulUpper spectator (childSumUpper divisor scalar)) :=
    (mul_le_mul hH hS' hS₀ (realGrid_nonneg spectator)).trans (realGrid_mul_le _ _)
  have hCompare := add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA hV₀)
    (mul_le_mul_of_nonneg_right hB hU₀))
    (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg (V * U)))
  exact hCompare.trans (realGrid_mixedChargeBase_le _ _ _ _ _ hU₀ hV' hU')

theorem realGrid_deletion_le {I : Type*} [Fintype I] (divisor matrix scalar : I → ℕ)
    (a b c spectator : ℕ) (hDivisor : ∀ i, 0 < divisor i)
    (v u : I → ℝ) (hV : ∀ i, 0 ≤ v i) (hU : ∀ i, 0 ≤ u i)
    (hMatrix : ∀ i, v i ≤ realGrid (matrix i)) (hScalar : ∀ i, u i ≤ realGrid (scalar i))
    {A B C H : ℝ} (hA : A ≤ realGrid a) (hB : B ≤ realGrid b) (hC : C ≤ realGrid c)
    (hH₀ : 0 ≤ H) (hH : H ≤ realGrid spectator) :
    let V := ∑ i, v i / (divisor i : ℝ)
    let U := H * ∑ i, u i / (divisor i : ℝ)
    (A * V + B * U + C * Real.sqrt (V * U)) / (995 / 1000 : ℝ) ≤
      realGrid (mixedChargeUpper a b c (childSumUpper divisor matrix)
        (mulUpper spectator (childSumUpper divisor scalar))) := by
  intro V U
  exact (div_le_div_of_nonneg_right (realGrid_deletionBase_le divisor matrix scalar a b c spectator
    hDivisor v u hV hU hMatrix hScalar hA hB hC hH₀ hH) (by norm_num)).trans (realGrid_discount_le _)

theorem realGrid_grid : realGrid grid = 1 := by
  unfold realGrid
  exact div_self (by unfold grid; positivity)

/-- Sequential upward rounding of spectator factors bounds their
ordinary product. The order may be chosen by the certificate. -/
theorem realGrid_foldl_product_le (rates : List ℕ) (init : ℕ) :
    realGrid init * (rates.map realGrid).prod ≤ realGrid (rates.foldl mulUpper init) := by
  induction rates generalizing init with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one, List.foldl_nil, le_refl]
  | cons n ns ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons, ← mul_assoc]
    have hp : 0 ≤ (ns.map realGrid).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact realGrid_nonneg k
    exact (mul_le_mul_of_nonneg_right (realGrid_mul_le init n) hp).trans (ih (mulUpper init n))

end PEPSProofs.ReadoutBorn.CheckerboardStar
