import PEPSProofs.CheckerboardSevenBondFusedCut
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_covers_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_weaken
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_degree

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_covers_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_covers_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_covers_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_covers_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixed_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_weaken, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_weaken, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_degree, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for conditional inverse moments on original two-site cuts."
