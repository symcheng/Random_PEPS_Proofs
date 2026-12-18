import PEPSProofs.CheckerboardStarTariffs

/-! Rational parameters common to the cut comparison and the finite price table. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardScale

def leg (black : Bool) : ℚ := if black then 28 / 25 else 481 / 500

def minRows (black : Bool) : ℕ := if black then 1 else 3

/-- If there is no traced leg, replacing o by 4 − o preserves parity. -/
def loss (t : ℕ) : ℚ := if t = 0 then 1 else 11 / 10

def discount (D o t : ℕ) : ℚ := if D = 7 ∧ o = 3 ∧ t = 0 then 203 / 250 else 1

def ratio (b : Bool) (o t i : ℕ) : ℚ :=
  loss t * leg (!b) ^ i / leg b ^ o

end PEPSProofs.ReadoutBorn.CheckerboardScale
