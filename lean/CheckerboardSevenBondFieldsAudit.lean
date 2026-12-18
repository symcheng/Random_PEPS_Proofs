import PEPSProofs.CheckerboardSevenBondFields
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.combined_mem
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_unique
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_outside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.retained_inj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.combined_mem, ``PEPSProofs.ReadoutBorn.mem_wickJoinMasks_first),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.combined_mem, ``PEPSProofs.ReadoutBorn.mem_wickJoinMasks_second),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.combined_mem, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.combined),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved, ``PEPSProofs.ReadoutBorn.support_ofSubtype_eq_mask),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.combined_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_unique, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_unique, ``Equiv.Perm.ofSubtype_injective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem, ``PEPSProofs.ReadoutBorn.wickPairMask_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem, ``PEPSProofs.ReadoutBorn.wickPairMask_eq_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem, ``PEPSProofs.ReadoutBorn.wickJoinMasks_eq_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem, ``PEPSProofs.ReadoutBorn.support_ofSubtype_eq_mask),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_outside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_moved),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_outside, ``PEPSProofs.ReadoutBorn.wickPairMasks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives, ``PEPSProofs.ReadoutBorn.wickReplicaCoefficient),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives, ``Finset.prod_eq_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_count, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_count, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_count, ``PEPSProofs.ReadoutBorn.wickEightSpinStates_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.retained_inj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_unique),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.retained_inj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.retained_inj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_survives),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``Fintype.sum_sigma),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``Finset.sum_image),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le, ``norm_sum_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Surviving Wick spins, exterior slots and mask multiplicity."
