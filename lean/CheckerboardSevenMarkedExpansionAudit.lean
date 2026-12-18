import PEPSProofs.CheckerboardSevenMarkedExpansion
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_expand
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_root_masks
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair, ``Equiv.arrowProdEquivProdArrow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.insertion),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.insertion),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``Finset.prod_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label, ``Finset.prod_sdiff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_expand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_expand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expand_at_label),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_expand, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_root_masks, ``Finset.sum_bij'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_expand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_root_masks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors, ``Finset.sum_filter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors, ``Finset.sum_comm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 coefficient determinant grouped by surviving supports"
