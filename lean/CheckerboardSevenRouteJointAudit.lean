import PEPSProofs.CheckerboardSevenRouteJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.joint_after_routes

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_face_moments),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.joint_after_routes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.joint_after_routes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.joint_after_routes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.joint_after_routes, ``PEPSProofs.ReadoutBorn.SevenBoundary.routed_cuts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the seed, full route and two remaining numerical inputs"
