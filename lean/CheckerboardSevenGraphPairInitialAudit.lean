import PEPSProofs.CheckerboardSevenGraphPairInitial
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.adjacent_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net, ``PEPSProofs.ReadoutBorn.SevenBoundary.card_records),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two, ``PEPSProofs.ReadoutBorn.SevenBoundary.empty_pair_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_trace_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the two-site segment from the fixed column to its unconditional paired budget"
