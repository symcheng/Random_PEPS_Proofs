import PEPSProofs.CheckerboardNinePaid
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.paid_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.paid_single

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_empty, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed, ``PEPSProofs.ReadoutBorn.CheckerboardNine.closed_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed, ``PEPSProofs.ReadoutBorn.gaussianGraph_weightedFresh_lintegral_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_single, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_single, ``PEPSProofs.ReadoutBorn.CheckerboardNine.core_base),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_single, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 ordinary fourth moments"
