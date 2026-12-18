import PEPSProofs.CheckerboardSevenGiftDimerColumns

/-! The rational part of the traced two-gift singleton at dimension seven.
The two compressed donors have independent seven-by-two Gaussian matrices.
Their determinant recurrence supplies the first sixteen angular moments.
At cutoff one the three remainder estimates have a common bound, using
two as a majorant of the sixth inverse angular moment. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper)

/-- Raw moments after dividing out the recipient's shape-392 radius. -/
def tracedSingletonRaw (k : ℕ) : ℚ :=
  ((4 ^ k * k.factorial : ℕ) : ℚ) / ((392 : ℕ).ascFactorial k : ℚ) *
    readTable (donorMomentTable 98 6 16 16) k 0 0

/-- The degree-seven Taylor polynomial and the common cutoff remainder. -/
def tracedSingletonAngularUpper : ℚ :=
  let C := singleGiftDimerCenteredMoment tracedSingletonRaw
  let P := ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * C j).sum
  P + 36 * (C 8 + sqrtUpper (C 16 * 2))

set_option maxHeartbeats 0 in
/-- The cubed comparison avoids rounding the shape-392 radial moment. -/
theorem tracedSingleton_numeric_check :
    0 ≤ tracedSingletonAngularUpper ∧
    radialMajorantQ 392 * tracedSingletonAngularUpper ^ 3 ≤ (101830 / 100000 : ℚ) ^ 3 := by
  decide +kernel

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
