import PEPSProofs.ReadoutWickSpin

/-! The independent sampling row of ext:thm:directprofiles, D = 9.
All 21 states, both predecessor counts, and both physical ranks.
The integer test clears the three powers of the physical rank and
three powers of nine per incoming edge. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def numerator (σ : WickSpin) : ℕ :=
  if wickSpinLength σ = 1 then 100000 else if wickSpinLength σ = 2 then 39617 else 26107

def rowNumerator (i : ℕ) : ℕ := if i = 1 then 1073411 else 1180314

def rankNumerator (r : ℕ) : ℕ := if r = 1 then 1000000 else 700982

def row (σ : WickSpin) (i r : ℕ) : ℕ :=
  ∑ τ ∈ wickSpinStates, numerator τ ^ (4 - i) * (9 ^ (3 - wickSpinDistance σ τ)) ^ i *
    r ^ (3 - wickSpinLength τ)

def denom (i r : ℕ) : ℕ := 100000 ^ (4 - i) * (9 ^ 3) ^ i * r ^ 3

def Checked : Prop :=
  ∀ σ ∈ wickSpinStates, ∀ i ∈ ({1, 2} : Finset ℕ), ∀ r ∈ ({1, 2} : Finset ℕ),
    row σ i r * (100000 ^ i * 1000000 ^ 3) ≤
      numerator σ ^ i * rowNumerator i * rankNumerator r ^ 2 * denom i r

set_option maxHeartbeats 0 in
theorem checked : Checked := by
  unfold Checked
  decide +kernel

theorem tests : wickSpinStates.card * ({1, 2} : Finset ℕ).card *
    ({1, 2} : Finset ℕ).card = 84 := by
  rw [wickSpinStates_card]
  decide

end PEPSProofs.ReadoutBorn.CheckerboardNine
