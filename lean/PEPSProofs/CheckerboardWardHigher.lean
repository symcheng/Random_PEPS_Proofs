import PEPSProofs.CheckerboardWardFour

/-! The selected four-copy Haar price in the D = 6 checkerboard
argument with p ≥ 3 physical rows. Verify each integer coefficient
of the Gram system, before evaluating it at the physical dimension. -/

open Matrix PermutationRepresentation TensorPower

noncomputable section

namespace PEPSProofs.ReadoutBorn

namespace HigherWard

private abbrev Perm4 := Equiv.Perm (Fin 4)

/-- A polynomial of degree at most seven, with integer coefficients. -/
private def value (v : ℕ → ℤ) (x : ℤ) := ∑ i ∈ Finset.range 8, v i * x ^ i

private def shifted (v : ℕ → ℤ) (m j : ℕ) : ℤ :=
  if m ≤ j ∧ j < m + 8 then v (j - m) else 0

private theorem shift_value (v : ℕ → ℤ) (x : ℤ) {m : ℕ} (hm : m ≤ 4) :
    (∑ j ∈ Finset.range 12, shifted v m j * x ^ j) = value v x * x ^ m := by
  interval_cases m <;> norm_num [Finset.sum_range_succ, value, shifted] <;> ring

private def denominator (i : ℕ) : ℤ :=
  [0, -6, 0, 294, 0, -3024, 0, 7776].getD i 0

private theorem denominator_value (p : ℤ) :
    value denominator p = 6 * p * (36 * p ^ 2 - 1) * (9 * p ^ 2 - 1) * (4 * p ^ 2 - 1) := by
  norm_num [value, denominator, Finset.sum_range_succ, List.getD]
  ring

/-- The eight possible numerators with common denominator
`6 * value denominator p`. The first three images determine a permutation. -/
private def row (σ : Perm4) (i : ℕ) : ℤ :=
  let a : List ℤ := match (σ 0).val, (σ 1).val, (σ 2).val with
    | 0, 1, 2 => [0, -490, 0, 1750, 0, -1260]
    | 0, 1, 3 => [-70, 0, 2590, 0, -10080, 0, 7560]
    | 0, 2, 1 | 0, 3, 2 | 1, 2, 3 | 1, 3, 0
    | 2, 0, 3 | 2, 1, 0 | 3, 0, 1 | 3, 1, 2 => [35, 0, 175, 0, -210]
    | 0, 2, 3 | 0, 3, 1 | 1, 2, 0 | 1, 3, 2
    | 2, 0, 1 | 2, 1, 3 | 3, 0, 2 | 3, 1, 0 => [0, -175, 0, 175]
    | 1, 0, 2 => [-70, 0, 2380, 0, -7350]
    | 1, 0, 3 => [0, 770, 0, -14630, 0, 44100]
    | 2, 3, 0 | 3, 2, 1 => [0, 140, 0, -1400, 0, 1260]
    | 2, 3, 1 | 3, 2, 0 => [-70, 0, 700, 0, -630]
    | _, _, _ => []
  a.getD i 0

private def rhs (π : Perm4) : ℤ :=
  6 * 6 ^ cbWardCount (π⁻¹ * cbWardAll4) - 6 ^ cbWardCount (π⁻¹ * cbWardDensity4)

set_option maxHeartbeats 4000000 in
private theorem gram_check (π : Perm4) (j : Fin 12) :
    (∑ σ, (6 : ℤ) ^ cbWardCount (π⁻¹ * σ) *
      shifted (row σ) (cbWardCount (π⁻¹ * σ)) j) =
    rhs π * shifted denominator (cbWardCount π) j := by
  revert π j
  decide +kernel

private theorem cycle_le (π : Perm4) : cbWardCount π ≤ 4 := by
  revert π
  decide +kernel

private theorem gram_equations (p : ℤ) (π : Perm4) :
    (∑ σ, value (row σ) p * (6 * p) ^ cbWardCount (π⁻¹ * σ)) =
      value denominator p * (rhs π * p ^ cbWardCount π) := by
  have h : (∑ j ∈ Finset.range 12, (∑ σ, (6 : ℤ) ^ cbWardCount (π⁻¹ * σ) *
      shifted (row σ) (cbWardCount (π⁻¹ * σ)) j) * p ^ j) =
      ∑ j ∈ Finset.range 12, rhs π * shifted denominator (cbWardCount π) j * p ^ j :=
    Finset.sum_congr rfl fun j hj ↦
      congrArg (fun z : ℤ ↦ z * p ^ j) (gram_check π ⟨j, Finset.mem_range.mp hj⟩)
  simp only [Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum, shift_value _ p (cycle_le _)] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_) (h.trans (by ring))
  rw [mul_pow]
  ring

private theorem denominator_pos {p : ℕ} (hp : 3 ≤ p) : 0 < value denominator p := by
  have h : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have h₂ : (9 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  rw [denominator_value]
  exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)

/-- Coefficients of the projected four-copy twirl on a white neighbor. -/
def fourCoeff (p : ℕ) : Equiv.Perm (Fin 4) → ℂ :=
  cbWardNumerator (fun σ ↦ value (row σ) p) (value denominator p).toNat

/-- The Gram certificate is for the actual unitary Haar average. -/
theorem four_twirl {p : ℕ} (hp : 3 ≤ p) :
    unitaryTwirl (cbWardLegOperator (Fin 6) (Fin p) cbWardAll4 -
        (1 / 6 : ℂ) • cbWardLegOperator (Fin 6) (Fin p) cbWardDensity4) =
      ∑ σ, fourCoeff p σ • permOp (copyPerm (Fin 6 × Fin p) 4) σ := by
  have hk : 4 ≤ Fintype.card (Fin 6 × Fin p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  apply (cbWard_twirl_iff hk _ _).mp
  intro π
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    cbWard_leg_rhs, cbWard_cycle_trace, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, cbWard_cycles_count, fourCoeff, cbWardNumerator, div_mul_eq_mul_div,
    ← Finset.sum_div]
  have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (gram_equations p π)
  simp only [rhs] at h
  push_cast at h
  have hd := denominator_pos hp
  have hd' : (value denominator p : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : ((value denominator p).toNat : ℂ) = (value denominator p : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hd.le
  rw [h, hcast]
  field_simp

/-- Expand at p = 3 to bound absolute sums coefficient by coefficient
on the whole half-line p ≥ 3. -/
private def translate (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 8, v j * (j.choose i : ℤ) * 3 ^ (j - i)

set_option maxHeartbeats 800000 in
private theorem translate_value (v : ℕ → ℤ) (x : ℤ) :
    value (translate v) x = value v (x + 3) := by
  norm_num [value, translate, Finset.sum_range_succ, Nat.choose]
  ring

private def budget (i : ℕ) : ℤ :=
  [0, 0, 630, 0, -8190, 0, 22680].getD i 0

private theorem budget_value (p : ℤ) :
    value budget p = 630 * p ^ 2 * (9 * p ^ 2 - 1) * (4 * p ^ 2 - 1) := by
  norm_num [value, budget, Finset.sum_range_succ, List.getD]
  ring

private theorem price_check (i : Fin 8) :
    (∑ σ, if cbWardKeep4 true σ then |translate (row σ) i| else 0) ≤ translate budget i := by
  revert i
  decide +kernel

private theorem numerator_price {p : ℕ} (hp : 3 ≤ p) :
    (∑ σ, if cbWardKeep4 true σ then |value (row σ) p| else 0) ≤ value budget p := by
  let x : ℤ := p - (3 : ℤ)
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hp)
  have hp' : (p : ℤ) = x + 3 := (sub_add_cancel _ _).symm
  rw [hp']
  simp only [← translate_value]
  unfold value
  calc
    _ ≤ ∑ σ, ∑ i ∈ Finset.range 8,
        (if cbWardKeep4 true σ then |translate (row σ) i| else 0) * x ^ i := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      split
      next =>
        simpa only [abs_mul, abs_of_nonneg hx, abs_pow] using
          Finset.abs_sum_le_sum_abs (fun i ↦ translate (row σ) i * x ^ i) (Finset.range 8)
      next => simp
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (price_check ⟨i, Finset.mem_range.mp hi⟩) (by positivity)

/-- The two-copy signal eigenvalue, before dividing the four-copy price. -/
def signal (p : ℕ) : ℝ := 35 * p / (36 * (p : ℝ) ^ 2 - 1)

theorem signal_pos {p : ℕ} (hp : 3 ≤ p) : 0 < signal p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_pos (by positivity) (by nlinarith)

private theorem budget_price {p : ℕ} (hp : 3 ≤ p) :
    (value budget p : ℝ) / (6 * (value denominator p : ℝ)) = signal p / 2 := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < 36 * (p : ℝ) ^ 2 - 1 := by nlinarith
  have h₂ : 0 < 9 * (p : ℝ) ^ 2 - 1 := by nlinarith
  have h₃ : 0 < 4 * (p : ℝ) ^ 2 - 1 := by nlinarith
  have h₀ : (0 : ℝ) < p := by linarith
  rw [budget_value, denominator_value, signal]
  push_cast
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- As in the two-row calculation, discard permutations fixing either
signal copy. The surviving norm sum is at most half the signal factor. -/
theorem four_price {p : ℕ} (hp : 3 ≤ p) :
    (∑ σ, if cbWardKeep4 true σ then ‖fourCoeff p σ‖ else 0) / signal p ≤ 1 / 2 := by
  rw [div_le_iff₀ (signal_pos hp), one_div, inv_mul_eq_div, ← budget_price hp,
    fourCoeff, cbWard_numerator_sum]
  have hcast : ((value denominator p).toNat : ℝ) = (value denominator p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (denominator_pos hp).le
  rw [hcast]
  have hd : 0 < (value denominator p : ℝ) := by exact_mod_cast denominator_pos hp
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Int.cast_natCast]
  apply Int.cast_le.mpr
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Int.natCast_natAbs] using
    numerator_price hp

private def identityCoeff (p : ℕ) : ℝ :=
  6 * ((p : ℝ) ^ 2 - 1) / (36 * (p : ℝ) ^ 2 - 1)

def pairCoeff (p : ℕ) (s : ℂ) (σ : Equiv.Perm (Fin 2)) : ℂ :=
  if σ = 1 then (identityCoeff p : ℂ) - s else (signal p : ℂ)

/-- The signal coefficient is obtained by twirling the same white site
with only two copies. This also handles an unselected leg at s = 0. -/
theorem pair_twirl {p : ℕ} (hp : 3 ≤ p) (s : ℂ) :
    unitaryTwirl (cbWardLegOperator (Fin 6) (Fin p) cbWardPair -
        s • cbWardLegOperator (Fin 6) (Fin p) (1 : Equiv.Perm (Fin 2))) =
      ∑ σ, pairCoeff p s σ • permOp (copyPerm (Fin 6 × Fin p) 2) σ := by
  have hk : 2 ≤ Fintype.card (Fin 6 × Fin p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  apply (cbWard_twirl_iff hk _ _).mp
  intro π
  have hπ : π = 1 ∨ π = cbWardPair := by
    simpa only [cbWard_pair_univ, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ π
  have hne : cbWardPair ≠ 1 := by decide
  have hinv : cbWardPair⁻¹ = cbWardPair := by decide
  have hsq : cbWardPair * cbWardPair = 1 := by decide
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({cbWardPair} : Finset _) := by decide
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 36 * (p : ℂ) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (show 36 * (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    cbWard_leg_rhs, cbWard_cycle_trace, Fintype.card_prod, Fintype.card_fin]
  rcases hπ with rfl | rfl <;>
    simp only [cbWard_pair_univ, Finset.sum_insert hnot, Finset.sum_singleton, pairCoeff,
      ↓reduceIte, ite_eq_right hne, hinv, inv_one, one_mul, mul_one, hsq, identityCoeff,
      signal, cbWard_pair_cycles.1, cbWard_pair_cycles.2] <;> push_cast <;>
    simp only [mul_comm (36 : ℂ) ((p : ℂ) ^ 2)] at hd ⊢ <;> field_simp [hd] <;> ring

theorem pair_price {p : ℕ} (hp : 3 ≤ p) :
    (∑ σ, ‖pairCoeff p 0 σ‖) ≤ 1 / 2 ∧
      ‖pairCoeff p (1 / 6) cbWardPair‖ = signal p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 36 * (p : ℝ) ^ 2 - 1 := by nlinarith
  have ha : 0 ≤ identityCoeff p := div_nonneg (by nlinarith) hd.le
  have hne : cbWardPair ≠ 1 := by decide
  rw [cbWard_pair_univ, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pairCoeff, ↓reduceIte, ite_eq_right hne, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_pos (signal_pos hp), and_true]
  rw [identityCoeff, signal, ← add_div, div_le_div_iff₀ hd (by norm_num)]
  nlinarith

/-- Product of the three first-moment Haar prices. This is the
coefficient bound only, before the spectator contraction. -/
theorem three_prices {p : ℕ} (hp : 3 ≤ p) (selected : Fin 3 → Bool) :
    (∏ j, if selected j then
      (∑ σ, if cbWardKeep4 true σ then ‖fourCoeff p σ‖ else 0) /
        ‖pairCoeff p (1 / 6) cbWardPair‖
      else ∑ σ, ‖pairCoeff p 0 σ‖) ≤ 1 / 8 := by
  rw [(pair_price hp).2]
  calc
    _ ≤ ∏ _ : Fin 3, (1 / 2 : ℝ) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro j _
        split
        · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split <;> simp) (signal_pos hp).le
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      · intro j _
        split
        · exact four_price hp
        exact (pair_price hp).1
    _ = _ := by norm_num

end HigherWard

end PEPSProofs.ReadoutBorn
