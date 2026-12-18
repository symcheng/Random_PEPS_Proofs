import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! In a white generation each retained leg is picked independently at its
black arm. Regroup the same choices at the white vertices to obtain the
binomial profile factors used by the numerical certificate. -/

open scoped BigOperators

namespace PEPSProofs.CheckerboardWhiteGeneration

variable {A V : Type*}

/-- The retained inputs are chosen separately at each black arm. -/
abbrev ArmChoices (near : A → V → Prop) := (a : A) → Finset {v : V // near a v}

/-- Count the same retained legs at their white endpoints instead. -/
abbrev ArrivalChoices (near : A → V → Prop) := (v : V) → Finset {a : A // near a v}

variable [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
variable (near : A → V → Prop) [DecidableRel near]

/-- Changing which endpoint records each retained leg is a bijection. -/
def armArrivalEquiv : ArmChoices near ≃ ArrivalChoices near where
  toFun choice v := Finset.univ.filter fun a => (⟨v, a.property⟩ : {w // near a.1 w}) ∈ choice a.1
  invFun choice a := Finset.univ.filter fun v => (⟨a, v.property⟩ : {b // near b v.1}) ∈ choice v.1
  left_inv choice := by
    funext a
    ext v
    simp
  right_inv choice := by
    funext v
    ext a
    simp

theorem mem_armArrivalEquiv (choice : ArmChoices near) (v : V) (a : {a : A // near a v}) :
    a ∈ armArrivalEquiv near choice v ↔ (⟨v, a.property⟩ : {w // near a.1 w}) ∈ choice a.1 := by
  simp [armArrivalEquiv]

private def edgeTranspose : (Σ a : A, {v : V // near a v}) ≃ (Σ v : V, {a : A // near a v}) where
  toFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  invFun p := ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_leg_weight {X : Type*} [Fintype X] [DecidableEq X] (kept : Finset X) :
    (∏ v, if v ∈ kept then (1 : ℚ) else 1 / 6) = 1 / (6 : ℚ) ^ (Fintype.card X - kept.card) := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const, one_div_pow]
  congr 3
  rw [← Finset.card_univ]
  have h : Finset.univ.filter (fun v => v ∉ kept) = Finset.univ \ kept := by ext v; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

/-- The product of omission weights is the same by arm or by arrival. -/
theorem armArrivalEquiv_weight (choice : ArmChoices near) :
    (∏ a, 1 / (6 : ℚ) ^ (Fintype.card {v : V // near a v} - (choice a).card)) =
      ∏ v, 1 / (6 : ℚ) ^ (Fintype.card {a : A // near a v} -
        (armArrivalEquiv near choice v).card) := by
  let left (p : Σ a : A, {v : V // near a v}) : ℚ := if p.2 ∈ choice p.1 then 1 else 1 / 6
  let right (p : Σ v : V, {a : A // near a v}) : ℚ :=
    if p.2 ∈ armArrivalEquiv near choice p.1 then 1 else 1 / 6
  calc
    _ = ∏ p, left p := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun a _ => (prod_leg_weight (choice a)).symm
    _ = ∏ p, right p := by
      refine Fintype.prod_equiv (edgeTranspose near) left right ?_
      rintro ⟨a, v⟩
      simp [left, right, edgeTranspose, mem_armArrivalEquiv]
    _ = _ := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun v _ => prod_leg_weight (armArrivalEquiv near choice v)

private theorem sum_arrival_profile {X : Type*} [Fintype X] (g : ℕ → ℕ → ℚ) (s t : ℕ) :
    (∑ kept : Finset X, (1 / (6 : ℚ) ^ (Fintype.card X - kept.card)) *
      g (s + kept.card) (t + (Fintype.card X - kept.card))) =
      ∑ j ∈ Finset.range (Fintype.card X + 1),
        ((Fintype.card X).choose j : ℚ) / (6 : ℚ) ^ (Fintype.card X - j) *
          g (s + j) (t + (Fintype.card X - j)) := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (x := (Finset.univ : Finset X))
    (fun j => (1 / (6 : ℚ) ^ (Fintype.card X - j)) * g (s + j) (t + (Fintype.card X - j))),
    Finset.card_univ]
  apply Finset.sum_congr rfl
  intro j _
  rw [nsmul_eq_mul]
  ring

/-- The exact white profile sum over actual arm-input choices factors
into one binomial expression per recipient. The test cost can be the
endpoint weight or the Haar factor, and can vary by recipient. -/
theorem sum_armChoices_profile_eq_prod (s t : V → ℕ) (g : V → ℕ → ℕ → ℚ) :
    (∑ choice : ArmChoices near,
      (∏ a, 1 / (6 : ℚ) ^ (Fintype.card {v : V // near a v} - (choice a).card)) *
        ∏ v, g v (s v + (armArrivalEquiv near choice v).card)
          (t v + (Fintype.card {a : A // near a v} - (armArrivalEquiv near choice v).card))) =
      ∏ v, ∑ j ∈ Finset.range (Fintype.card {a : A // near a v} + 1),
        ((Fintype.card {a : A // near a v}).choose j : ℚ) /
          (6 : ℚ) ^ (Fintype.card {a : A // near a v} - j) *
            g v (s v + j) (t v + (Fintype.card {a : A // near a v} - j)) := by
  let cost (v : V) (kept : Finset {a : A // near a v}) : ℚ :=
    (1 / (6 : ℚ) ^ (Fintype.card {a : A // near a v} - kept.card)) *
      g v (s v + kept.card) (t v + (Fintype.card {a : A // near a v} - kept.card))
  calc
    _ = ∑ choice : ArrivalChoices near, ∏ v, cost v (choice v) := by
      refine Fintype.sum_equiv (armArrivalEquiv near) _ _ fun choice => ?_
      rw [armArrivalEquiv_weight near choice, ← Finset.prod_mul_distrib]
    _ = ∏ v, ∑ kept, cost v kept := (Fintype.prod_sum cost).symm
    _ = _ := Finset.prod_congr rfl fun v _ => sum_arrival_profile (g v) (s v) (t v)

end PEPSProofs.CheckerboardWhiteGeneration
