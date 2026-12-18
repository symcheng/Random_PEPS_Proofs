import PEPSProofs.CheckerboardSevenGiftDimerColumns

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper)

def smallRecipientRawCertificate : ℕ → ℚ
  | 0 => mkRat 1 1
  | 1 => mkRat 1 1
  | 2 => mkRat 794192 792495
  | 3 => mkRat 2660842002 2643851375
  | 4 => mkRat 176745142666904 174498103650035
  | 5 => mkRat 1103322633152450536 1080063944273875725
  | 6 => mkRat 12821465434473857654437952 12418369899104506130342725
  | 7 => mkRat 20292409307534921432981666736 19404944804340701279273542085
  | 8 => mkRat 34055608936198601318393344 32083716654860254898310225
  | 9 => mkRat 40061266214314005848520563555715712 37101769342279312328439030627967875
  | 10 => mkRat 1758405554299113589280262579682151378944 1597382410488516014317919105455231389615
  | 11 => mkRat 97262201124877793553158757219521100159563776 86474296791795814435100550773818951276808025
  | 12 => mkRat 17417817153346357852901396553920583924360231643136 15121962053340514927166381881769525587328398550475
  | 13 => mkRat 182060670183453631413059553939893713081082639853744128 153993918956268005279455497339850664990651541700356375
  | 14 => mkRat 1235932231322454326666884445032543303991624917677743570944 1016103208579775054835607189947447971163315755986184814375
  | 15 => mkRat 2294296497443459270707507425079999433284050541289317476352 1828985775443595098704092941905406348093968360775132665875
  | 16 => mkRat 5592362734239346412154188632771749816145242936592863516786688 4312338405075692412834892703912753991818499120397154390863425
  | _ => 0

def integerInverseRadialQ (q p : ℕ) : ℚ :=
  (q : ℚ) ^ p / ((q - p).ascFactorial p : ℚ)

/-- The exchanged-end bound for the thirtieth inverse angular moment. -/
def smallRecipientInverseThirtyQ : ℚ :=
  integerInverseRadialQ 49 30 / integerInverseRadialQ 98 30 *
    ((4772 : ℕ).ascFactorial 30 : ℚ) / ((7 : ℚ) ^ (30 : ℕ) * ((656 : ℕ).ascFactorial 30 : ℚ))

def smallRecipientCutoffTail (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  ((13 / 25 : ℚ) ^ k)⁻¹ * singleGiftDimerCenteredMoment raw 8 +
    sqrtUpper (singleGiftDimerCenteredMoment raw 16 *
      ((13 / 25 : ℚ) ^ (30 - 2 * k) * smallRecipientInverseThirtyQ))

def smallRecipientCutoffAngularUpper (raw : ℕ → ℚ) : ℚ :=
  ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * singleGiftDimerCenteredMoment raw j).sum +
    (4 / 5 : ℚ) * (smallRecipientCutoffTail raw 3 + 8 * smallRecipientCutoffTail raw 2 +
      36 * smallRecipientCutoffTail raw 1)

set_option maxHeartbeats 0 in
theorem smallRecipientRawCertificate_cube_check :
    radialMajorantQ 98 * radialMajorantQ 4802 *
      smallRecipientCutoffAngularUpper smallRecipientRawCertificate ^ 3 ≤
        checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 1 ^ 3 := by
  decide +kernel

#print axioms smallRecipientRawCertificate_cube_check

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
