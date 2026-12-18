import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBounds

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper)

def narrowSevenRowRawCertificate : ℕ → ℚ
  | 0 => mkRat 1 1
  | 1 => mkRat 1 1
  | 2 => mkRat 5488 5445
  | 3 => mkRat 696878 680625
  | 4 => mkRat 4949536648 4721277825
  | 5 => mkRat 820131447912 758027384125
  | 6 => mkRat 309553687865928128 275033408121828675
  | 7 => mkRat 21100253895752124688 17877171527918863875
  | 8 => mkRat 334609987119212342272 268157572918782958125
  | 9 => mkRat 111319787984433563635072 83694958036540147708125
  | 10 => mkRat 331652292933014575406338048 231990970683031657637236125
  | 11 => mkRat 3353122142652904989161166848 2163843053825368006689129675
  | 12 => mkRat 1088913438220157787885082829735936 642715483062479932186838741716875
  | 13 => mkRat 5081335835552468921762241267666944 2719180889879722790021240830340625
  | 14 => mkRat 69676614059861244713356660313080692736 33503027744208064495851708270626840625
  | 15 => mkRat 1043469615541286973829496340014467072 446707036589440859944689443608357875
  | 16 => mkRat 87621740386097674705651159890697302212608 33083212471221307975675689131523705894075
  | _ => 0

def narrowSevenRowTaylorCenter : ℚ := 27 / 25

def narrowSevenRowShiftedMoment (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (Nat.choose k j : ℚ) * (-narrowSevenRowTaylorCenter⁻¹) ^ j * raw j).sum

def narrowSevenRowShiftedInverseSixQ : ℚ :=
  narrowSevenRowTaylorCenter ^ (6 : ℕ) * sevenRowDimerInverseQ 14 6

/-- A rational upper bound for the shift's inverse eight-thirds power. -/
def narrowSevenRowScaleUpper : ℚ := 162892084541 / 200000000000

theorem narrowSevenRowScaleCube_check :
    (narrowSevenRowTaylorCenter ^ (8 : ℕ))⁻¹ ≤ narrowSevenRowScaleUpper ^ (3 : ℕ) := by
  decide +kernel

def narrowSevenRowAngularUpper (raw : ℕ → ℚ) : ℚ :=
  narrowSevenRowScaleUpper *
    (((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * narrowSevenRowShiftedMoment raw j).sum +
      (5 / 2 : ℚ) * sqrtUpper (narrowSevenRowShiftedMoment raw 16 * narrowSevenRowShiftedInverseSixQ) +
      100 * narrowSevenRowShiftedMoment raw 8)

set_option maxHeartbeats 0 in
theorem narrowSevenRowRawCertificate_cube_check :
    radialMajorantQ 98 * radialMajorantQ 98 *
      narrowSevenRowAngularUpper narrowSevenRowRawCertificate ^ 3 ≤
        checkerboardSevenInverseEndpoint (.inr (.inr (0, 0))) 1 ^ 3 := by
  decide +kernel

#print axioms narrowSevenRowScaleCube_check
#print axioms narrowSevenRowRawCertificate_cube_check

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
