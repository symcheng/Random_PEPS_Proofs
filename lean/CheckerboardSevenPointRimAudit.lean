import PEPSProofs.CheckerboardSevenPointRim
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.no_loop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_inj
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_config
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_field
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_point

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.no_loop, ``PEPSProofs.ReadoutBorn.SevenBoundary.Core),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.no_loop, ``Finset.mem_singleton),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_inj, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointIndex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_inj, ``PEPSProofs.ReadoutBorn.SevenBoundary.atPoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_config, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointIndex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_config, ``PEPSProofs.ReadoutBorn.SevenBoundary.atPoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_config, ``TNLean.PEPS.graphRegionIncidentConfigEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_field, ``PEPSProofs.ReadoutBorn.SevenBoundary.no_loop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_field, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_config),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_field, ``TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_field, ``Fintype.sum_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_field, ``Fintype.prod_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_field)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the native singleton tensor with its actual incident labels"
