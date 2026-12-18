import PEPSProofs.CheckerboardStarGeometry
import PEPSProofs.CheckerboardStarGrid
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! A single rounded deletion charge on an actual projected cut. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def spectators (c : Cut G) (x : V) : Finset V := (c.selected.image Prod.fst).erase x

def endpointHaar (c : Cut G) (black : V → Bool) (y : V) : ℚ :=
  haar (black y) (c.profile y).1 (c.profile y).2

theorem endpointHaar_nonneg (c : Cut G) (black : V → Bool) (y : V) :
    0 ≤ endpointHaar c black y := by
  unfold endpointHaar haar
  split <;> positivity

/-- Each spectator contributes one Haar factor. Multiply the rounded
factors in ascending order of their grid prices, as in the finite checker. -/
def spectatorUpper (c : Cut G) (black : V → Bool) (x : V) : ℕ :=
  (((spectators c x).sort).map fun y ↦ roundUp (endpointHaar c black y)).mergeSort.foldl mulUpper grid

theorem spectatorFactor_le_realGrid (c : Cut G) (black : V → Bool) (x : V) :
    (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) ≤ realGrid (spectatorUpper c black x) := by
  let S := spectators c x
  let f : V → ℝ := fun y ↦ endpointHaar c black y
  let a : V → ℕ := fun y ↦ roundUp (endpointHaar c black y)
  have hSort : (S.sort.map f).prod = ∏ y ∈ S, f y :=
    ((S.sort_perm_toList (· ≤ ·)).map f).prod_eq.trans (S.prod_map_toList f)
  rw [← hSort]
  refine (List.prod_map_le_prod_map₀ f (fun y ↦ realGrid (a y))
    (fun y _ ↦ by
      change 0 ≤ (endpointHaar c black y : ℝ)
      exact_mod_cast endpointHaar_nonneg c black y)
    (fun y _ ↦ realGrid_roundUp_ge (endpointHaar c black y))).trans ?_
  have hPerm := ((List.mergeSort_perm (S.sort.map a) (fun u v ↦ u ≤ v)).map realGrid).prod_eq.symm
  have hMap : (S.sort.map fun y ↦ realGrid (a y)).prod =
      ((S.sort.map a).map realGrid).prod := by simp only [List.map_map, Function.comp_def]
  rw [hMap, hPerm]
  simpa only [realGrid_grid, one_mul, spectatorUpper, S, a] using
    realGrid_foldl_product_le (S.sort.map a).mergeSort grid

/-- Both child sums range over the same allowed subsets of fresh legs. -/
abbrev Inputs (c : Cut G) (x : V) := ↥((c.freshNeighbors x).powerset)

def inputDivisor (c : Cut G) (x : V) (J : Inputs c x) : ℕ :=
  6 ^ ((c.freshNeighbors x).card - J.val.card)

def cutMixedChargeUpper (c : Cut G) (black : V → Bool) (x : V)
    (matrix scalar : Inputs c x → ℕ) : ℕ :=
  let o := (c.profile x).1
  let t := (c.profile x).2
  let b := black x
  mixedChargeUpper (roundUp (matrixPrice b o t)) (roundUp (scalarPrice b o t))
    (roundUp (crossPrice b o t)) (childSumUpper (inputDivisor c x) matrix)
    (mulUpper (spectatorUpper c black x) (childSumUpper (inputDivisor c x) scalar))

/-- For all subset charges of this cut, the integer one-deletion row
dominates the real deletion price and its depth discount. -/
theorem cutMixedCharge_le_realGrid (c : Cut G) (black : V → Bool) (x : V)
    (matrix scalar : Inputs c x → ℕ) (v u : Inputs c x → ℝ)
    (hV : ∀ J, 0 ≤ v J) (hU : ∀ J, 0 ≤ u J)
    (hMatrix : ∀ J, v J ≤ realGrid (matrix J)) (hScalar : ∀ J, u J ≤ realGrid (scalar J)) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let b := black x
    let X := ∑ J, v J / (inputDivisor c x J : ℝ)
    let Y := (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
      ∑ J, u J / (inputDivisor c x J : ℝ)
    ((matrixPrice b o t : ℝ) * X + (scalarPrice b o t : ℝ) * Y +
      (crossPrice b o t : ℝ) * Real.sqrt (X * Y)) / (995 / 1000 : ℝ) ≤
      realGrid (cutMixedChargeUpper c black x matrix scalar) := by
  intro o t b X Y
  apply realGrid_deletion_le (inputDivisor c x) matrix scalar _ _ _ _
    (fun J ↦ pow_pos (by decide : 0 < (6 : ℕ)) _) v u hV hU hMatrix hScalar
  · exact realGrid_roundUp_ge _
  · exact realGrid_roundUp_ge _
  · exact realGrid_roundUp_ge _
  · exact Finset.prod_nonneg fun y _ ↦ by exact_mod_cast endpointHaar_nonneg c black y
  · exact spectatorFactor_le_realGrid c black x

end PEPSProofs.ReadoutBorn.CheckerboardStar
