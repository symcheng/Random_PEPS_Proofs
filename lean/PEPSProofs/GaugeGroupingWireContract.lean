import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Contraction of the identity labels along the routed paths of a gate tile. -/

open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

private def wireDelta {X : Type*} [DecidableEq X] (a b : X) : ℂ := if a = b then 1 else 0

/-- Local copy tensors and the two open legs of a wire segment. -/
def wirePathTerm {X : Type*} [DecidableEq X] {n : ℕ} (a b : X)
    (labels : Fin (n + 1) → X) : ℂ :=
  wireDelta a (labels 0) *
    (∏ i : Fin n, wireDelta (labels i.castSucc) (labels i.succ)) *
    wireDelta (labels (Fin.last n)) b

private theorem wirePathTerm_eq {X : Type*} [DecidableEq X] {n : ℕ} (a b : X)
    (labels : Fin (n + 1) → X) :
    wirePathTerm a b labels = if labels = (fun _ ↦ a) ∧ a = b then 1 else 0 := by
  classical
  by_cases ha : a = labels 0
  · by_cases hsteps : ∀ i : Fin n, labels i.castSucc = labels i.succ
    · have hconst : labels = fun _ ↦ a := by
        funext i
        induction i using Fin.induction with
        | zero => exact ha.symm
        | succ i hi => exact (hsteps i).symm.trans hi
      subst labels
      simp [wirePathTerm, wireDelta]
    · push Not at hsteps
      obtain ⟨i, hi⟩ := hsteps
      have hprod : (∏ j : Fin n, wireDelta (labels j.castSucc) (labels j.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wireDelta, hi])
      have hnot : labels ≠ fun _ ↦ a := by
        intro h
        exact hi ((congrFun h i.castSucc).trans (congrFun h i.succ).symm)
      simp [wirePathTerm, hprod, hnot]
  · have hnot : labels ≠ fun _ ↦ a := fun h ↦ ha (congrFun h 0).symm
    simp [wirePathTerm, wireDelta, ha, hnot]

/-- A routed path of any length contracts to the identity on its two endpoint labels. -/
theorem sum_wirePathTerm {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (a b : X) :
    ∑ labels : Fin (n + 1) → X, wirePathTerm a b labels = wireDelta a b := by
  classical
  simp_rw [wirePathTerm_eq]
  by_cases h : a = b
  · simp only [h, and_true, wireDelta, ite_true]
    rw [Finset.sum_eq_single (fun _ : Fin (n + 1) ↦ b)]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · simp [h, wireDelta]

private def wirePathKernel {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (a b : X) : ℂ :=
  ∑ labels : Fin (n + 1) → X, wirePathTerm a b labels

private def wirePairKernel {X : Type*} [Fintype X] [DecidableEq X] (n m : ℕ)
    (a b : X × X) : ℂ :=
  wirePathKernel n a.1 b.1 * wirePathKernel m a.2 b.2

private theorem sum_wirePairKernel_mul {X : Type*} [Fintype X] [DecidableEq X] (n m : ℕ)
    (a : X × X) (F : X × X → ℂ) :
    ∑ b, wirePairKernel n m a b * F b = F a := by
  classical
  simp only [wirePairKernel, wirePathKernel, sum_wirePathTerm]
  rw [Finset.sum_eq_single a]
  · simp [wireDelta]
  · intro b _ hb
    by_cases h : a.1 = b.1
    · have h' : a.2 ≠ b.2 := fun he ↦ hb (Prod.ext h he).symm
      simp [wireDelta, h']
    · simp [wireDelta, h]
  · simp

/-- Contraction of the four identity routes into the gate and the independent idle route.
The route lengths are arbitrary and can be set to the certified neighboring paths. -/
def routedGateAmplitude {X : Type*} [Fintype X] [DecidableEq X]
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (gate : (X × X) → (X × X) → ℂ)
    (input output : (X × X) × X) : ℂ :=
  wirePathKernel n₄ input.2 output.2 *
  ∑ a, wirePairKernel n₀ n₁ input.1 a *
    ∑ b, wirePairKernel n₂ n₃ output.1 b * gate b a

theorem routedGateAmplitude_eq {X : Type*} [Fintype X] [DecidableEq X]
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (gate : (X × X) → (X × X) → ℂ)
    (input output : (X × X) × X) :
    routedGateAmplitude n₀ n₁ n₂ n₃ n₄ gate input output =
      (if input.2 = output.2 then 1 else 0) * gate output.1 input.1 := by
  simp only [routedGateAmplitude, sum_wirePairKernel_mul, wirePathKernel, sum_wirePathTerm,
    wireDelta]

end PEPSProofs.GaugeGrouping
