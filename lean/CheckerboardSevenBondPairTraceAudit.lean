import PEPSProofs.CheckerboardSevenBondPairTrace
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.second_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_eq, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.dimerBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.second_degree, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.second_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair_order)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the traced dimer bounds with at least one extra closed leg."
