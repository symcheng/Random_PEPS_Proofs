import PEPSProofs.CheckerboardSevenBondSlot
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_inactive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_active
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_expand
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_inactive, ``PEPSProofs.ReadoutBorn.wickDelta),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_active, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_active, ``PEPSProofs.ReadoutBorn.wickWeightedSitePair_eq_centeredGram),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slot_active, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_product, ``Finset.prod_mul_prod_compl),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_product, ``Finset.prod_coe_sort),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_product, ``PEPSProofs.ReadoutBorn.wickReplicaSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_expand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_expand, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_integrable, ``PEPSProofs.ReadoutBorn.wickWeightedProduct_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_integrable, ``PEPSProofs.ReadoutBorn.wickReplicaSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_expand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integrable, ``MeasureTheory.integrable_finsetSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_expand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entries_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral, ``PEPSProofs.ReadoutBorn.wickReplicaSite_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral, ``MeasureTheory.integral_finsetSum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Centered Gram slots and the native site integral at fixed bond labels."
