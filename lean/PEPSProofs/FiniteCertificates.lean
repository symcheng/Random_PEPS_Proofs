module

public import Mathlib.Algebra.Order.Field.Rat

/-! Exact arithmetic leaves of `fd:lem:bitdecay`, `prop:readout-cavity-bound` and
`thm:readout-born-locality`. The probabilistic estimates using these
inequalities are separate results in the manuscript. -/

@[expose] public section

namespace PEPSProofs

namespace RationalPercolation

def spin (d : ℚ) : ℚ := 1 + 5 / (2 * d) + 9 / (2 * d ^ 2) + 3 / d ^ 3

def inverseFourth (d : ℚ) : ℚ := d ^ 4 / ((d - 1) * (d - 2) * (d - 3) * (d - 4))

def scaledInverseFourth (d : ℚ) : ℚ := inverseFourth (2 * d)

def xBar : ℚ := 3909 / 5000
def thetaBar : ℚ := 2179 / 10000
def xPrime : ℚ := 15639 / 20000
def rho : ℚ := 99991 / 100000
def prefactor : ℚ := 20000000
def fractionalPrefactor : ℚ := 6 * 1005 ^ 2

set_option maxRecDepth 20000 in
theorem area_comparison :
    ((spin 27 * scaledInverseFourth 27) ^ 2 *
      (spin 729 * scaledInverseFourth 729) ^ 3 / 8) ^ 999 < xBar ^ 6000 := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem boundary_comparison :
    (spin 27 * scaledInverseFourth 27 ^ 7 * scaledInverseFourth 729 ^ 6 / 27 ^ 6) ^ 999 <
      thetaBar ^ 12000 := by
  decide +kernel

theorem interval_and_rate :
    xBar < xPrime ∧ xPrime ≤ 1 - thetaBar ∧
      xBar / xPrime = 5212 / 5213 ∧ xBar / xPrime < rho ^ 2 := by
  decide +kernel

theorem inverse_fourth_lt_two : scaledInverseFourth 27 < 2 := by
  decide +kernel

theorem log_prefactor :
    0 < prefactor - 2 * fractionalPrefactor ∧
      18 * fractionalPrefactor < (prefactor - 2 * fractionalPrefactor) ^ 2 := by
  decide +kernel

end RationalPercolation

namespace Readout

open RationalPercolation (inverseFourth)

/-- The fourth-moment row at a prescribed history or at a true Born history. -/
def spin (born : Bool) (d : ℚ) : ℚ :=
  if born then 1 + 6 / d + 10 / d ^ 2 + 4 / d ^ 3
  else (1 + 1 / d) * (1 + 2 / d) * (1 + 3 / d)

def deletionFourth (born : Bool) (d : ℚ) : ℚ :=
  inverseFourth d * inverseFourth (if born then 2 * d else d)

def purity (q : ℚ) : ℚ := (1 - q) ^ 2 + q ^ 2

/-- Eighth power of the rooted support size bound before the torus correction. -/
def sizeRateEighth (born : Bool) (d q : ℚ) : ℚ :=
  let core := deletionFourth born (d ^ 2)
  let area := purity q ^ 4 * (spin born (d ^ 2)) ^ 4 * core ^ 2
  let edge := (spin born d) ^ 2 * deletionFourth born d * core ^ 2 / d ^ 4
  area * (1035118 / 1000000) ^ 8 * max 1 (edge / (3695 / 10000) ^ 8) ^ 2

theorem prescribed_at_thirteen : sizeRateEighth false 13 (1 / 4) < (985 / 1000) ^ 8 := by
  decide +kernel

theorem prescribed_at_sixteen : sizeRateEighth false 16 (2 / 25) < (987 / 1000) ^ 8 := by
  decide +kernel

theorem true_history_at_twelve : sizeRateEighth true 12 (23 / 100) < (99972 / 100000) ^ 8 := by
  decide +kernel

theorem true_history_at_thirteen : sizeRateEighth true 13 (2 / 25) < (99756 / 100000) ^ 8 := by
  decide +kernel

theorem true_history_at_sixteen : sizeRateEighth true 16 (1 / 16) < (99858 / 100000) ^ 8 := by
  decide +kernel

theorem true_history_at_six :
    let a : ℚ := 1 - 2 * (499 / 1000)
    (990025 / 1000000) * (1 + a) ^ 2 / (1 - a) ^ 3 < 99998 / 100000 := by
  decide +kernel

end Readout

end PEPSProofs
