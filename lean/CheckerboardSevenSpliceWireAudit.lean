import PEPSProofs.CheckerboardSevenSpliceWire
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.unsort_on
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.unsort_off
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wire_on
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wire_off
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.seam_unique
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wire_away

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.unsort_on, ``PEPSProofs.ReadoutBorn.SevenBoundary.sortBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.unsort_off, ``PEPSProofs.ReadoutBorn.SevenBoundary.sortBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.unsort_off, ``PEPSProofs.ReadoutBorn.SevenBoundary.otherBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_on, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_on, ``PEPSProofs.ReadoutBorn.SevenBoundary.unsort_on),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_on, ``TNLean.PEPS.graphRegionIncidentConfigEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_off, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_off, ``PEPSProofs.ReadoutBorn.SevenBoundary.unsort_off),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_off, ``TNLean.PEPS.graphRegionIncidentConfigEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.seam_unique, ``Subtype.ext),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_away, ``PEPSProofs.ReadoutBorn.SevenBoundary.wire_off),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wire_away, ``PEPSProofs.ReadoutBorn.SevenBoundary.seam_unique)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the sending endpoint and all other incident slots of the native region"
