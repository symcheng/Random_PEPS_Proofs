import PEPSProofs.CheckerboardSevenGiftDimerAverageFastBell
import Lean

/-! Compute data for the six-row Bell calculation once per degree.
The evaluator only proposes rows. Each update is proved in Lean. -/

namespace PEPSProofs.ReadoutBorn

open Lean SevenGiftCertificate

private def sixBellData (degree : ℕ) : Array (List (List ℕ × ℚ)) := Id.run do
  let mut rows : Array (List (List ℕ × ℚ)) := #[[([], 1)]]
  for k in [:degree] do
    let next := dimerFastBellStep 6 k fun j ↦ rows[j]!
    rows := rows.push next
  return rows

elab "sixBellData% " degree:num : term =>
  return toExpr (sixBellData degree.getNat)

end PEPSProofs.ReadoutBorn
