import PEPSProofs.CheckerboardEightWindowData
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.potential_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.checked_of_batches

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.potential_free, ``PEPSProofs.ReadoutBorn.CheckerboardEight.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.CheckedWindows),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound, ``PEPSProofs.ReadoutBorn.readoutEight_wordDecode_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.windowTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.upper),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.checked_of_batches, ``PEPSProofs.ReadoutBorn.readoutEight_shapeCheckRange_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.checked_of_batches, ``PEPSProofs.ReadoutBorn.CheckerboardEight.windowTest)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: colored potential and exhaustive word indexing."
