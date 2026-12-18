import PEPSProofs.CheckerboardNineDimerRemainder
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_remainder
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.small_inverse
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.regular_inverse
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.angular_majorant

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.regular_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_remainder),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_majorant, ``PEPSProofs.ReadoutBorn.CheckerboardNine.small_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.angular_majorant, ``PEPSProofs.ReadoutBorn.CheckerboardNine.regular_inverse)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for degree ten upper bound for the inverse fourth power"
