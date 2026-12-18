import PEPSProofs.CheckerboardSevenMarkedSwap
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_active
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_twice
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_compatible
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_marked
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_at_mem
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_outside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.root_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ordinary_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_active, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_active, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_active, ``ManyBody.Edge.ofAdj_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_twice, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_marked, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_marked, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside, ``ManyBody.Edge.ofAdj_eq_of_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_at_mem, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_at_mem, ``PEPSProofs.incidentToTouch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_at_mem, ``PEPSProofs.ReadoutBorn.replicaAtSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_outside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_outside, ``PEPSProofs.ReadoutBorn.replicaAtSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ordinary_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_at_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ordinary_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.root_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unitCoeff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_exchange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_twice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_neg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exchange_twice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel, ``Finset.sum_involution)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 exchange and cancellation in the paired bond coefficients"
