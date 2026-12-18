import PEPSProofs.CheckerboardSevenPointReceive
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.deposit_distinct
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.received_point
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.last_received
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.last_empty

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.deposit_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.Distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.deposit_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.deposit_distinct, ``TNLean.PEPS.regionJoiningEdge_boundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposited_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.one_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.received_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.received_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_received, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_white),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.last_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the last actual graph singleton with zero or one incoming marked edge"
