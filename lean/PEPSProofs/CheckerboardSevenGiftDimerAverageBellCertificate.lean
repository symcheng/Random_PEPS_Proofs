import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData0
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData1
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData2
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData3
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData4
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateData5

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Compact rational Bell coefficients indexed by normalized degree. -/
def singleGiftDimerBellCertificateRows : ℕ → List (List ℕ × ℚ)
  | 0 => singleGiftDimerBellCertificateRows0
  | 1 => singleGiftDimerBellCertificateRows1
  | 2 => singleGiftDimerBellCertificateRows2
  | 3 => singleGiftDimerBellCertificateRows3
  | 4 => singleGiftDimerBellCertificateRows4
  | 5 => singleGiftDimerBellCertificateRows5
  | 6 => singleGiftDimerBellCertificateRows6
  | 7 => singleGiftDimerBellCertificateRows7
  | 8 => singleGiftDimerBellCertificateRows8
  | 9 => singleGiftDimerBellCertificateRows9
  | 10 => singleGiftDimerBellCertificateRows10
  | 11 => singleGiftDimerBellCertificateRows11
  | 12 => singleGiftDimerBellCertificateRows12
  | 13 => singleGiftDimerBellCertificateRows13
  | 14 => singleGiftDimerBellCertificateRows14
  | 15 => singleGiftDimerBellCertificateRows15
  | 16 => singleGiftDimerBellCertificateRows16
  | _ => []

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
