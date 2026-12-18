import PEPSProofs.CheckerboardSevenBondCycles
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_involutive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_match
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_invariant
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_wires
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_cycles
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_cycle_kernel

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_involutive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_match, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.linked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_match, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_match, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_invariant, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_match),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_wires, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wire_invariant),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_wires, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_wires, ``Equiv.sumArrowEquivProdArrow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_cycles, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_wires),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_cycles, ``PEPSProofs.ReadoutBorn.wickInvariantFunction_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_cycles, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value, ``PEPSProofs.ReadoutBorn.finProdFinEquiv_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value, ``Finset.prod_mul_prod_compl),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_cycles),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.scale_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_mobius),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value, ``Complex.norm_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_cycle_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_cycle_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_cycle_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fieldBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_cycle_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelWeight)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Exact rational paired kernel by cycle counts of crossed slots, applied to the sampling moment."
