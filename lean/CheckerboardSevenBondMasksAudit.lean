import PEPSProofs.CheckerboardSevenBondMasks
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.nonempty_eval
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_eval
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_off
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_orientations
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonempty_eval, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonempty_eval, ``Finset.sum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonempty_eval),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval_sum, ``PEPSProofs.ReadoutBorn.wickPairMasks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_eval, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_eval, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_eval),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packPair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots, ``Fin.prod_univ_two),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_slots),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum, ``Finset.sum_coe_sort),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected, ``PEPSProofs.ReadoutBorn.wickRootWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.projected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_off, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_off, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_off, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_projected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairEval_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_orientations, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_orientations, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairSum_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_orientations, ``Finset.mul_prod_erase),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_orientations),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_pairSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks, ``PEPSProofs.ReadoutBorn.sum_wickRootWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Resolve both root orientations and each centered pair mask before label summation."
