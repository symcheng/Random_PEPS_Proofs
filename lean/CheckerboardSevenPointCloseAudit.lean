import PEPSProofs.CheckerboardSevenPointClose
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_split
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_received
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_light_dark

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.activePair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_chain),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairRate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.last_received),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairRate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_received),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_received, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge, ``ManyBody.Edge.ofAdj_endpoints),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge, ``ManyBody.Edge.ofAdj),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_light_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_received),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_light_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_light_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_light_dark, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for paired prices for a whole segment ending in a one-gift singleton"
