import PEPSProofs.CheckerboardNineStrips
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.strip_offsets
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.strip_shift
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.strip_balance
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.translate_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.correction_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.correction_sum

open Lean Elab Command

-- Check the transitive axioms of public project theorems, including imported proof terms.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    if (`PEPSProofs).isPrefixOf name then
      if let .thmInfo _ := info then
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter (fun axiomName ↦ !standard.contains axiomName)
        unless extra.isEmpty do
          throwError m!"{name} uses nonstandard axioms: {extra}"
        count := count + 1
  unless count > 0 do
    throwError "No PEPSProofs theorems found"
  logInfo m!"Checked axioms for {count} PEPSProofs theorem declarations"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_shift, ``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_offsets),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_balance, ``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_shift),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.translate_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_balance),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.translate_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.correction_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.correction),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.correction_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.correction_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.correction_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.translate_sum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 strip potential cancellation under all orientations"
