import PEPSProofs.CheckerboardSevenBondCrossing
import PEPSProofs.ReadoutWickEightJucysStep

/-! Deleting an uncrossed label shortens the endpoint and the wiring by the same amount. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "len" => wickSpinLength
local notation "dist₈" => wickSpinDistance

def deleteSlot {J : Type*} [DecidableEq J] (j : J) (x : Equiv.Perm J) : Equiv.Perm J :=
  Equiv.swap j (x j) * x

theorem deleteSlot_symm (j : Fin 8) (x : WickEightSpin) :
    (deleteSlot j x).symm = deleteSlot j x.symm := by
  change (Equiv.swap j (x j) * x)⁻¹ = Equiv.swap j (x⁻¹ j) * x⁻¹
  rw [mul_inv_rev, Equiv.swap_inv, Equiv.mul_swap_eq_swap_mul,
    show x⁻¹ (x j) = j from x.symm_apply_apply j, Equiv.swap_comm]

theorem deleteSlot_length {J : Type*} [DecidableEq J] [Fintype J]
    (j : J) (x : Equiv.Perm J) :
    len (deleteSlot j x) + (if x j = j then 0 else 1) = len x := by
  by_cases h : x j = j
  · rw [deleteSlot, h, ite_eq_left rfl, Equiv.swap_self, add_zero]
    exact congrArg wickSpinLength (one_mul x)
  rw [ite_eq_right h]
  exact wickLength_remove_label x j h

theorem deleteSlot_fixed (j k : Fin 8) (x : WickEightSpin) (h : j = k ∨ x k = k) :
    deleteSlot j x k = k := by
  rcases h with rfl | h
  · simp [deleteSlot]
  by_cases h' : j = k
  · subst j; simp [deleteSlot, h]
  have hne : x j ≠ k := by rw [← h]; exact x.injective.ne h'
  simp [deleteSlot, Equiv.swap_apply_def, h, Ne.symm h', hne.symm]

theorem deleteSlot_left {P : Pattern} {j : Fin 8} (hj : pairOf j ∉ P) (x y : WickEightSpin) :
    wiring (deleteSlot j x) y P = deleteSlot (.inl j) (wiring x y P) := by
  have h : wiring x y P (.inl j) = .inl (x j) := by
    change Equiv.sumCongr x y.symm (cross P (.inl j)) = _
    simp [cross, hj]
  conv_rhs => unfold deleteSlot
  rw [h]
  apply Equiv.ext
  intro u
  change Equiv.sumCongr (deleteSlot j x) y.symm (cross P u) =
    Equiv.swap (.inl j) (.inl (x j)) (Equiv.sumCongr x y.symm (cross P u))
  cases cross P u <;> simp [deleteSlot, Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem deleteSlot_right {P : Pattern} {j : Fin 8} (hj : pairOf j ∉ P) (x y : WickEightSpin) :
    wiring x (deleteSlot j y) P = deleteSlot (.inr j) (wiring x y P) := by
  have h : wiring x y P (.inr j) = .inr (y.symm j) := by
    change Equiv.sumCongr x y.symm (cross P (.inr j)) = _
    simp [cross, hj]
  conv_rhs => unfold deleteSlot
  rw [h]
  apply Equiv.ext
  intro u
  change Equiv.sumCongr x (deleteSlot j y).symm (cross P u) =
    Equiv.swap (.inr j) (.inr (y.symm j)) (Equiv.sumCongr x y.symm (cross P u))
  rw [deleteSlot_symm]
  cases cross P u <;> simp [deleteSlot, Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem loops_delete (u : Wires) (σ : Equiv.Perm Wires) :
    loops (deleteSlot u σ) = loops σ + (if σ u = u then 0 else 1) := by
  have h := deleteSlot_length u σ
  have h₀ := wickSpinLength_add_orbitCount σ
  have h₁ := wickSpinLength_add_orbitCount (deleteSlot u σ)
  unfold loops
  omega

theorem loops_delete_pair {P : Pattern} {j : Fin 8} (hj : pairOf j ∉ P) (x y : WickEightSpin) :
    loops (wiring (deleteSlot j x) (deleteSlot j y) P) + len (deleteSlot j x) + len (deleteSlot j y) =
      loops (wiring x y P) + len x + len y := by
  rw [deleteSlot_left hj, loops_delete]
  have hl : wiring x (deleteSlot j y) P (.inl j) = .inl (x j) := by
    change Equiv.sumCongr x (deleteSlot j y).symm (cross P (.inl j)) = _
    simp [cross, hj]
  have hr : wiring x y P (.inr j) = .inr (y.symm j) := by
    change Equiv.sumCongr x y.symm (cross P (.inr j)) = _
    simp [cross, hj]
  rw [hl, deleteSlot_right hj, loops_delete, hr]
  simp only [Sum.inl.injEq, Sum.inr.injEq, y.symm_apply_eq, eq_comm (a := j) (b := y j)]
  have hx := deleteSlot_length j x
  have hy := deleteSlot_length j y
  omega

end PEPSProofs.ReadoutBorn.CheckerboardSeven
