import PEPSProofs.CheckerboardSevenBondSeedJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedRemainder),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.append_seed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_face_moments),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SevenWindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedRemainder),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.routedCuts_of_remainder)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the common product bound and the remaining Gaussian segments in the D=7 sampler."
