import PEPSProofs.GaugeGroupingWireContract
import Mathlib.Data.Matrix.Basic

/-! An arbitrary inserted matrix is propagated unchanged through one straight copy wire. -/

open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

/-- The interior coefficient of a copy path with one bond resolved by a matrix. -/
def wireCutFactor {X : Type*} [DecidableEq X] {n : ℕ}
    (K : Matrix X X ℂ) (cut : Fin n) (q : Fin (n + 1) → X) (j : Fin n) : ℂ :=
  if j = cut then K (q j.succ) (q j.castSucc)
  else if q j.succ = q j.castSucc then 1 else 0

/-- The label on each side of the insertion, with the left and right endpoints prescribed. -/
def wireCutLabels {X : Type*} {n : ℕ} (cut : Fin n) (a b : X) : Fin (n + 1) → X :=
  fun j ↦ if j.val ≤ cut.val then a else b

/-- Copy constraints on every uncut edge determine both sides of the wire separately. -/
theorem wireCutLabels_unique {X : Type*} {n : ℕ} (cut : Fin n) (a b : X)
    (q : Fin (n + 1) → X) (h₀ : q 0 = a) (hₙ : q (Fin.last n) = b)
    (h : ∀ j : Fin n, j ≠ cut → q j.succ = q j.castSucc) :
    q = wireCutLabels cut a b := by
  have hleft (j : Fin (n + 1)) : j.val ≤ cut.val → q j = a := by
    induction j using Fin.induction with
    | zero => exact fun _ ↦ h₀
    | succ j ih =>
      intro hj
      have hc : j ≠ cut := fun he ↦ by subst j; exact (Nat.not_succ_le_self _) hj
      exact (h j hc).trans (ih (by change j.val ≤ cut.val; change j.val + 1 ≤ cut.val at hj; omega))
  have hright (j : Fin (n + 1)) : cut.val < j.val → q j = b := by
    induction j using Fin.reverseInduction with
    | last => exact fun _ ↦ hₙ
    | cast j ih =>
      intro hj
      have hc : j ≠ cut := fun he ↦ by subst j; exact (Nat.lt_irrefl _) hj
      exact (h j hc).symm.trans (ih (by change cut.val < j.val + 1; change cut.val < j.val at hj; omega))
  funext j
  unfold wireCutLabels
  by_cases hj : j.val ≤ cut.val
  · rw [ite_eq_left hj]
    exact hleft j hj
  · rw [ite_eq_right hj]
    exact hright j (Nat.lt_of_not_ge hj)

/-- For any cut position, the entire wire contracts to the inserted matrix. -/
theorem wireCut_contraction {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (K : Matrix X X ℂ) (cut : Fin n) (a b : X) :
    (∑ q : Fin (n + 1) → X,
      if q 0 = a ∧ q (Fin.last n) = b then ∏ j : Fin n, wireCutFactor K cut q j else 0) = K b a := by
  classical
  let q₀ := wireCutLabels cut a b
  rw [Finset.sum_eq_single q₀]
  · have h₀ : q₀ 0 = a := by unfold q₀ wireCutLabels; rw [Fin.val_zero, ite_eq_left (Nat.zero_le _)]
    have hₙ : q₀ (Fin.last n) = b := by
      unfold q₀ wireCutLabels
      rw [Fin.val_last, ite_eq_right (Nat.not_le_of_lt cut.isLt)]
    rw [ite_eq_left ⟨h₀, hₙ⟩, Finset.prod_eq_single cut]
    · unfold wireCutFactor q₀ wireCutLabels
      rw [ite_eq_left rfl, Fin.val_succ, Fin.val_castSucc,
        ite_eq_right (Nat.not_succ_le_self _), ite_eq_left (Nat.le_refl _)]
    · intro j _ hj
      unfold wireCutFactor
      rw [ite_eq_right hj]
      have hq : q₀ j.succ = q₀ j.castSucc := by
        unfold q₀ wireCutLabels
        rw [Fin.val_succ, Fin.val_castSucc]
        have hneq : j.val ≠ cut.val := fun he ↦ hj (Fin.ext he)
        by_cases ht : j.val ≤ cut.val
        · rw [ite_eq_left ht, ite_eq_left (by omega : j.val + 1 ≤ cut.val)]
        · rw [ite_eq_right ht, ite_eq_right (by omega : ¬ j.val + 1 ≤ cut.val)]
      rw [ite_eq_left hq]
    · simp
  · intro q _ hq
    split
    · next h =>
      by_contra hterm
      apply hq
      apply wireCutLabels_unique cut a b q h.1 h.2
      intro j hj
      by_contra hneq
      exact hterm (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [wireCutFactor, hj, hneq]))
    · rfl
  · simp

end PEPSProofs.GaugeGrouping
