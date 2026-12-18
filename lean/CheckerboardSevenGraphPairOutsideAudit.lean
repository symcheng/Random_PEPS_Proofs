import PEPSProofs.CheckerboardSevenGraphPairOutside
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.read_plug
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.read_join
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_plug, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_plug, ``PEPSProofs.ReadoutBorn.SevenBoundary.asRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_plug, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_join, ``PEPSProofs.ReadoutBorn.SevenBoundary.asRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_join, ``PEPSProofs.ReadoutBorn.SevenBoundary.joinLabels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.read_join, ``PEPSProofs.ReadoutBorn.SevenBoundary.packRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.read_plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.read_join),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug_combine),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge, ``PEPSProofs.ReadoutBorn.SevenBoundary.merge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge, ``PEPSProofs.ReadoutBorn.SevenBoundary.repackLabels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_merge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.repackLabels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for repacking all exposed indices without changing the launch cost"
