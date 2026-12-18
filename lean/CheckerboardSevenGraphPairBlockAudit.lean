import PEPSProofs.CheckerboardSevenGraphPairBlock
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.card_records
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.card_records, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.card_records, ``PEPSProofs.ReadoutBorn.SevenBoundary.Records),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.adjacent_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.card_records),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_pair_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the graph dimer with arbitrary joint incoming purification and all actual support degrees"
