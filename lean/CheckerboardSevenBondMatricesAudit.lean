import PEPSProofs.CheckerboardSevenBondMatrices
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.columnNumber_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_positive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_height
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.matrixIndex_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_strip_checks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.columnNumber_eq, ``finFunctionFinEquiv_apply),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.columnNumber_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.columnNumber),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripMatrices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripHeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_positive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripMatrices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_height, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripHeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrixIndex_lt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrixIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrixIndex_lt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrix_positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.matrixIndex_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenStrips)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The twelve normalized integer kernels give a common mass bound for both colors."
