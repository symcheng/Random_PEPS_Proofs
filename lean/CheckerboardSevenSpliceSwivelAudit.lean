import PEPSProofs.CheckerboardSevenSpliceSwivel
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slots_apply
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.swivel_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.swivel_apply
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_off
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_on
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.physical_swivel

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slots_apply, ``PEPSProofs.ReadoutBorn.SevenBoundary.slots),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.swivel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_preserving, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_preserving, ``PEPSProofs.gaussianRotateRows_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_apply, ``PEPSProofs.ReadoutBorn.SevenBoundary.slots_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_apply, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_apply, ``PEPSProofs.coordinate_gaussianRotateRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_preserving, ``PEPSProofs.gaussianGraphSplit_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_off, ``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_off, ``PEPSProofs.splitFreshVertex_symm_off_root),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_on, ``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_on, ``PEPSProofs.splitFreshVertex_symm_root),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_swivel, ``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_on),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_swivel, ``PEPSProofs.ReadoutBorn.SevenBoundary.swivel_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_swivel, ``PEPSProofs.ReadoutBorn.SevenBoundary.physicalField)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the joint rotation of a physical row and its marked virtual label"
