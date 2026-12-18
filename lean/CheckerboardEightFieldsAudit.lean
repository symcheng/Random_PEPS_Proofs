import PEPSProofs.CheckerboardEightFields
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.crossing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.physical_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.field_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_tagged
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.field_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.crossing, ``PEPSProofs.ReadoutBorn.wickSpinLength_pos_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.crossing, ``PEPSProofs.ReadoutBorn.wickSpinLength_inv),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.physical_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rank_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.physical_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le, ``PEPSProofs.ReadoutBorn.wickGraphSpinWeight_le_gauged_of_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le, ``PEPSProofs.ReadoutBorn.wickGraphSpinWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_tagged, ``PEPSProofs.ReadoutBorn.CheckerboardEight.choices_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_tagged, ``Finset.sum_nbij'),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_tagged, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.field_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_tagged),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.peel)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 field bijection and the mixed physical row bound"
