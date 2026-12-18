import PEPSProofs.CheckerboardSevenBondCrossing
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.crossedSlots
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_support
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_cycles
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fill_crossing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_disjoint
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_full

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossedSlots, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossedSlots),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_cycles, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_support),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_cycles, ``Equiv.Perm.cycleType_of_pow_prime_eq_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_cycles, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_involutive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fill_crossing, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fill_crossing, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_disjoint, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_disjoint, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixesOutside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_disjoint, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_disjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fill_crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_support),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.crossing_cycles),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_full, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_full, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_full, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit fixed labels and the distance formula for all eight crossings."
