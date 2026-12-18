import PEPSProofs.CheckerboardSevenBondEight
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_four
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.term_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integral
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join, ``PEPSProofs.ReadoutBorn.mem_wickJoinMasks_first),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join, ``PEPSProofs.ReadoutBorn.mem_wickJoinMasks_second),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join, ``Fin.prod_univ_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_four, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_join),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_four, ``Fin.prod_univ_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_masks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.signedMark),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.term_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.term_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.term_product, ``Finset.prod_mul_distrib),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.term_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand, ``Fintype.sum_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integral, ``MeasureTheory.integral_const_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable, ``MeasureTheory.integrable_finsetSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_expand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourTerm_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral, ``MeasureTheory.integral_finsetSum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Exact four-replica expansion, joined masks and signed fourth moment."
