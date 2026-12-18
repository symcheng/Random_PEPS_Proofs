import PEPSProofs.CheckerboardSevenBondPhysical
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_price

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_sum, ``PEPSProofs.ReadoutBorn.sum_wickJoinWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_sum, ``PEPSProofs.ReadoutBorn.sum_wickRootWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot, ``Fin.append_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot, ``Fin.append_right),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_nonneg, ``PEPSProofs.ReadoutBorn.effectWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_nonneg, ``PEPSProofs.ReadoutBorn.wickRootWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weightsEight_slot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_trace, ``PEPSProofs.ReadoutBorn.effectWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_trace, ``PEPSProofs.ReadoutBorn.wickRootWeights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.effects_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.wickMixedPhysicalFactor_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.wickSpinLength_ofSubtype),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.wickPhysicalFactor_traced),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price, ``PEPSProofs.ReadoutBorn.wickMixedPhysicalFactor_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg, ``Finset.prod_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coeff_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_price, ``norm_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Physical weights with sharp history and the exact trace factor at unreported nonroot sites."
