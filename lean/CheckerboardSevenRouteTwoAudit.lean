import PEPSProofs.CheckerboardSevenRouteTwo
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.widen_seam
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_tail
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_two_donors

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.widen_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.widen_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.widen_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_tail, ``PEPSProofs.ReadoutBorn.SevenBoundary.addArrival),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_tail, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_tail, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_tail, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.widen_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.two_tail),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_two_donors, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_two_donors)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Two distinct independent donors send to the same terminal site"
