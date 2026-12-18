import PEPSProofs.CheckerboardSevenFanGraph
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.graph_send
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attached_send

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_ne),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attached_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.graph_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attached_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attached_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for outgoing comparison with actual graph columns and arbitrary fixed pending state"
