import PEPSProofs.CheckerboardEightStrips
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.strip_color
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.strip_balance
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.orbit_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.total_difference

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_color, ``PEPSProofs.ReadoutBorn.CheckerboardEight.opposite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_color, ``PEPSProofs.ReadoutBorn.CheckerboardNine.stripShift),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_balance, ``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_color),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_balance, ``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_shift),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_balance, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.orbit_eq, ``List.sum_ofFn),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.total_difference, ``PEPSProofs.ReadoutBorn.CheckerboardEight.orbit_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.total_difference, ``PEPSProofs.ReadoutBorn.CheckerboardEight.strip_balance)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: joint translation of the word and its checkerboard color."
