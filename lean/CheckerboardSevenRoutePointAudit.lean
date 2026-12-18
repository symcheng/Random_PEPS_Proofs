import PEPSProofs.CheckerboardSevenRoutePoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.no_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_send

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.count_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.card_records),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.no_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.no_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.no_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.noInputs)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Single-site route step and terminating a stock of up to two incoming links"
