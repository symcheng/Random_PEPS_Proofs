import PEPSProofs.CheckerboardStarStep

/-! Integer deletion charges indexed by multisets of divisor-price pairs.
The multiset keeps every child occurrence while forgetting its position. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

/-- The arithmetic input records the divisor and the already bounded child price. -/
def pricedInputs {I : Type*} [Fintype I] (divisor price : I → ℕ) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun i ↦ (divisor i, price i)

def pricedInputSum (entries : Multiset (ℕ × ℕ)) : ℕ :=
  (entries.map fun (divisor, price) ↦ divUpper price divisor).sum

theorem pricedInputSum_eq {I : Type*} [Fintype I] (divisor price : I → ℕ) :
    pricedInputSum (pricedInputs divisor price) = childSumUpper divisor price := by
  simp only [pricedInputSum, pricedInputs, childSumUpper, Finset.sum, Multiset.map_map, Function.comp_def]

/-- A last deletion uses only its row coefficients, rounded spectator
product, and the divisor-price pairs within each type of child. -/
inductive TerminalRow where
  | detached (tariff price : ℕ)
  | signed (tariff : ℕ) (matrix : Multiset (ℕ × ℕ))
  | mixed (a b g spectator : ℕ) (matrix scalar : Multiset (ℕ × ℕ))

def TerminalRow.undiscountedCharge : TerminalRow → ℕ
  | .detached tariff price => mulUpper tariff price
  | .signed tariff matrix => mulUpper tariff (pricedInputSum matrix)
  | .mixed a b g spectator matrix scalar =>
    mixedChargeBase a b g (pricedInputSum matrix) (mulUpper spectator (pricedInputSum scalar))

/-- Charge one deletion at a chosen exact rate `numerator / denominator`. -/
def TerminalRow.chargeAt (row : TerminalRow) (numerator denominator : ℕ) : ℕ :=
  divUpper (denominator * row.undiscountedCharge) numerator

def TerminalRow.charge (row : TerminalRow) : ℕ := row.chargeAt 995 1000

theorem TerminalRow.realGrid_chargeAt_le (row : TerminalRow) {numerator denominator : ℕ}
    (hNum : 0 < numerator) (hDen : 0 < denominator) :
    realGrid row.undiscountedCharge / ((numerator : ℝ) / denominator) ≤
      realGrid (row.chargeAt numerator denominator) := by
  have hNum' : 0 < (numerator : ℝ) := by exact_mod_cast hNum
  have hDen' : 0 < (denominator : ℝ) := by exact_mod_cast hDen
  have he : realGrid row.undiscountedCharge / ((numerator : ℝ) / denominator) =
      realGrid (denominator * row.undiscountedCharge) / numerator := by
    simp only [realGrid, Nat.cast_mul]
    field_simp [hNum'.ne', hDen'.ne']
  rw [he]
  exact realGrid_div_le _ _ hNum

theorem terminalRow_signed_eq {I : Type*} [Fintype I] (tariff : ℕ) (divisor matrix : I → ℕ) :
    (TerminalRow.signed tariff (pricedInputs divisor matrix)).charge =
      discountUpper (mulUpper tariff (childSumUpper divisor matrix)) := by
  simp only [TerminalRow.charge, TerminalRow.chargeAt, TerminalRow.undiscountedCharge,
    discountUpper, pricedInputSum_eq]

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- This is the same integer mixed charge as the one on the actual cut,
computed solely from the arithmetic data in the last row. -/
theorem terminalRow_mixed_eq (c : Cut G) (black : V → Bool) (x : V)
    (matrix scalar : Inputs c x → ℕ) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let b := black x
    (TerminalRow.mixed (roundUp (matrixPrice b o t)) (roundUp (scalarPrice b o t))
      (roundUp (crossPrice b o t)) (spectatorUpper c black x)
      (pricedInputs (inputDivisor c x) matrix) (pricedInputs (inputDivisor c x) scalar)).charge =
      cutMixedChargeUpper c black x matrix scalar := by
  simp only [TerminalRow.charge, TerminalRow.chargeAt, TerminalRow.undiscountedCharge,
    pricedInputSum_eq, cutMixedChargeUpper, mixedChargeUpper, discountUpper]

/-- A mixed row bounds the actual one-step charge at any positive exact
deletion rate, with each child's error bounded by its own grid cell. -/
theorem cutTerminalRow_mixed_chargeAt_le (c : Cut G) (black : V → Bool) (x : V)
    (matrix scalar : Inputs c x → ℕ) (v u : Inputs c x → ℝ)
    (hV : ∀ J, 0 ≤ v J) (hU : ∀ J, 0 ≤ u J)
    (hMatrix : ∀ J, v J ≤ realGrid (matrix J)) (hScalar : ∀ J, u J ≤ realGrid (scalar J))
    {numerator denominator : ℕ} (hNum : 0 < numerator) (hDen : 0 < denominator) :
    let o := (c.profile x).1
    let t := (c.profile x).2
    let b := black x
    let X := ∑ J, v J / (inputDivisor c x J : ℝ)
    let Y := (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
      ∑ J, u J / (inputDivisor c x J : ℝ)
    let row := TerminalRow.mixed (roundUp (matrixPrice b o t)) (roundUp (scalarPrice b o t))
      (roundUp (crossPrice b o t)) (spectatorUpper c black x)
      (pricedInputs (inputDivisor c x) matrix) (pricedInputs (inputDivisor c x) scalar)
    ((matrixPrice b o t : ℝ) * X + (scalarPrice b o t : ℝ) * Y +
      (crossPrice b o t : ℝ) * Real.sqrt (X * Y)) / ((numerator : ℝ) / denominator) ≤
      realGrid (row.chargeAt numerator denominator) := by
  intro o t b X Y row
  have hRate : 0 ≤ (numerator : ℝ) / denominator := by positivity
  refine (div_le_div_of_nonneg_right ?_ hRate).trans (row.realGrid_chargeAt_le hNum hDen)
  simp only [row, TerminalRow.undiscountedCharge, pricedInputSum_eq]
  apply realGrid_deletionBase_le (inputDivisor c x) matrix scalar _ _ _ _
    (fun J ↦ pow_pos (by decide : 0 < (6 : ℕ)) _) v u hV hU hMatrix hScalar
  · exact realGrid_roundUp_ge _
  · exact realGrid_roundUp_ge _
  · exact realGrid_roundUp_ge _
  · exact Finset.prod_nonneg fun y _ ↦ by exact_mod_cast endpointHaar_nonneg c black y
  · exact spectatorFactor_le_realGrid c black x

end PEPSProofs.ReadoutBorn.CheckerboardStar
