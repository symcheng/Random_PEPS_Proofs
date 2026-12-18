import PEPSProofs.CheckerboardSevenBondTriangle

/-! Restore all crossings on labels fixed at both ends and read the full contraction as a distance. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "len" => wickSpinLength
local notation "dist₈" => wickSpinDistance

theorem crossedSlots (Q : Pattern) :
    (∑ j : Fin 8, if pairOf j ∈ Q then (1 : ℕ) else 0) = 2 * Q.card := by
  rw [← (finProdFinEquiv (m := 4) (n := 2)).sum_comp
    (fun j ↦ if pairOf j ∈ Q then (1 : ℕ) else 0), Fintype.sum_prod_type]
  simp only [finProdFinEquiv_pair, pairOf_index, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id]

def crossing (Q : Pattern) : Equiv.Perm Wires := (cross_involutive Q).toPerm

theorem crossing_support (Q : Pattern) : (crossing Q).support.card = 4 * Q.card := by
  have hl (j : Fin 8) : crossing Q (.inl j) ≠ .inl j ↔ pairOf j ∈ Q := by
    change cross Q (.inl j) ≠ .inl j ↔ _
    by_cases h : pairOf j ∈ Q <;> simp [cross, h]
  have hr (j : Fin 8) : crossing Q (.inr j) ≠ .inr j ↔ pairOf j ∈ Q := by
    change cross Q (.inr j) ≠ .inr j ↔ _
    by_cases h : pairOf j ∈ Q <;> simp [cross, h]
  rw [Equiv.Perm.support, Finset.card_filter, Fintype.sum_sum_type]
  simp only [hl, hr, crossedSlots]
  omega

theorem crossing_cycles (Q : Pattern) : (crossing Q).cycleType.card = 2 * Q.card := by
  have ht : crossing Q ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext (cross_involutive Q)
  have h := (crossing Q).sum_cycleType
  rw [Equiv.Perm.cycleType_of_pow_prime_eq_one ht, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_id, crossing_support] at h
  omega

theorem fill_crossing (x y : WickEightSpin) (P : Pattern) :
    wiring x y Finset.univ = wiring x y P * crossing Pᶜ := by
  apply Equiv.ext
  intro u
  change Equiv.sumCongr x y.symm (cross Finset.univ u) =
    Equiv.sumCongr x y.symm (cross P (cross Pᶜ u))
  rcases u with j | j <;> by_cases h : pairOf j ∈ P <;> simp [cross, h]

def fixesOutside (P : Pattern) (x : WickEightSpin) : Prop :=
  ∀ j, pairOf j ∉ P → x j = j

theorem crossing_disjoint {x y : WickEightSpin} {P : Pattern}
    (hx : fixesOutside P x) (hy : fixesOutside P y) :
    Equiv.Perm.Disjoint (wiring x y P) (crossing Pᶜ) := by
  intro u
  change Equiv.sumCongr x y.symm (cross P u) = u ∨ cross Pᶜ u = u
  rcases u with j | j
  · by_cases h : pairOf j ∈ P
    · right; simp [cross, h]
    left; simp [cross, h, hx j h]
  by_cases h : pairOf j ∈ P
  · right; simp [cross, h]
  left; simp [cross, h, y.symm_apply_eq.mpr (hy j h).symm]

theorem loops_fill {x y : WickEightSpin} {P : Pattern}
    (hx : fixesOutside P x) (hy : fixesOutside P y) :
    loops (wiring x y P) + 2 * P.card = loops (wiring x y Finset.univ) + 8 := by
  have hd := crossing_disjoint hx hy
  have h := Finset.card_le_univ (wiring x y P * crossing Pᶜ).support
  rw [hd.card_support_mul, crossing_support, Finset.card_compl, Fintype.card_fin] at h
  have hp := Finset.card_le_univ P
  rw [Fintype.card_fin] at hp
  unfold loops
  rw [fill_crossing x y P, hd.cycleType_mul, Multiset.card_add, hd.card_support_mul,
    crossing_support, crossing_cycles, Finset.card_compl, Fintype.card_fin]
  omega

theorem loops_full (x y : WickEightSpin) :
    loops (wiring x y Finset.univ) + dist₈ x y = 8 := by
  have h : freeValue 7 x y Finset.univ = ((7 : ℚ)⁻¹) ^ dist₈ x y := by
    apply Rat.cast_injective (α := ℂ)
    rw [← freePairs_value, free_full_value, wickSpinEdgeWeight]
    push_cast
    rfl
  rw [freeValue, Finset.card_univ, Fintype.card_fin] at h
  change (7 : ℚ) ^ loops (wiring x y Finset.univ) / 7 ^ 8 = (7⁻¹ : ℚ) ^ dist₈ x y at h
  rw [inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add] at h
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 7)).injective h

end PEPSProofs.ReadoutBorn.CheckerboardSeven
