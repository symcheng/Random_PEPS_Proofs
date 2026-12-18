import PEPSProofs.FiniteCertificates
import Mathlib.Data.Finset.Card

/-! The 24 rational inequalities for the independent D = 9 dimer profile
with i + j ≥ 3. Split the integer exponent of J into two natural powers
so that the same price also covers the remaining (1,1) rows. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def dim (i m : ℕ) : ℕ := (2 - m) * 9 ^ i

def broad (a b : ℕ) : ℚ :=
  RationalPercolation.inverseFourth (min a b * 9 : ℕ) *
    RationalPercolation.inverseFourth (max a b : ℕ)

def pairPrice (i j m n : ℕ) : ℚ :=
  (1032409 / 1000000) ^ 2 * (1013760 / 1000000) ^ (3 - (i + j)) /
    (1013760 / 1000000) ^ (i + j - 3) * (1023791 / 1000000) ^ (m + n)

def LargeChecked : Prop :=
  ∀ i ∈ ({1, 2, 3} : Finset ℕ), ∀ j ∈ ({1, 2, 3} : Finset ℕ), 3 ≤ i + j →
    ∀ m ∈ ({0, 1} : Finset ℕ), ∀ n ∈ ({0, 1} : Finset ℕ), m + n ≤ 1 →
      broad (dim i 0) (dim j 0) * broad (dim i m) (dim j n) ≤ pairPrice i j m n ^ 4

set_option maxHeartbeats 0 in
theorem large_rows : LargeChecked := by
  unfold LargeChecked
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardNine
