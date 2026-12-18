import PEPSProofs.CheckerboardSevenBondTrace
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.left_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.right_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_allowed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.partial_resolution
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate, ``PEPSProofs.ReadoutBorn.wickMatchingWeight_eq_ite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate, ``Equiv.arrowProdEquivProdArrow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_eliminate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rightSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_trace, ``Equiv.arrowCongr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index, ``PEPSProofs.ReadoutBorn.wickEightReplicaIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_allowed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.allowed_packed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_allowed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_allowed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.linked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.partial_resolution, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_entry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.partial_resolution, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.partial_resolution, ``Fintype.prod_ite_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.partial_resolution),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_allowed)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Trace form of an arbitrary free subset of pairs and the slot matching equations."
