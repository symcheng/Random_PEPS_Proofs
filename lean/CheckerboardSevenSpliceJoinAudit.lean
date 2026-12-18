import PEPSProofs.CheckerboardSevenSpliceJoin
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.outer_sides
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.left_external
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.right_external
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.plug_left
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.plug_right
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.field_union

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outer_sides, ``TNLean.PEPS.IsRegionBoundaryEdge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.left_external, ``PEPSProofs.ReadoutBorn.SevenBoundary.Cross),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.left_external, ``Finset.disjoint_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.right_external, ``PEPSProofs.ReadoutBorn.SevenBoundary.Cross),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.right_external, ``Finset.disjoint_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique, ``TNLean.PEPS.IsRegionBoundaryEdge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique, ``Finset.disjoint_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_left, ``PEPSProofs.ReadoutBorn.SevenBoundary.left_external),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_left, ``PEPSProofs.ReadoutBorn.SevenBoundary.combine),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_left, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_left, ``PEPSProofs.GaugeGrouping.finiteGluingBoundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.right_external),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.combine),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.field_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.field_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.field_union, ``PEPSProofs.GaugeGrouping.graphOpenRegionNetwork_union_fin)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for actual TNLean gluing across a disjoint pair of regions"
