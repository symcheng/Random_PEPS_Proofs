import PEPSProofs.CheckerboardSevenGraphPairSeam
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.adjacent_count
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.addBond_distinct
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.adjacent_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.addBond_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.addBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.addBond_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.Distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.addBond_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_reindex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph, ``PEPSProofs.ReadoutBorn.SevenBoundary.internalBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph, ``PEPSProofs.ReadoutBorn.SevenBoundary.addBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_on_graph),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.addBond_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.patch_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment, ``TNLean.PEPS.regionJoiningEdge_boundary)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the actual adjacent graph integral with its single internal bond"
