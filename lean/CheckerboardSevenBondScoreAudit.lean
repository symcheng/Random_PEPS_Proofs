import PEPSProofs.CheckerboardSevenBondScore
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.driftQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ_upper
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest_sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cost_example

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinQ_upper),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.localScore),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ_upper),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cost_example, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The rational test is sufficient for the exact signed window inequality, with the original slack."
