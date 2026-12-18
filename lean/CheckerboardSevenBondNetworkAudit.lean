import PEPSProofs.CheckerboardSevenBondNetwork
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.group_legs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_legs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.normalized_coefficients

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network, ``TNLean.PEPS.graphBondNetwork),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network, ``PEPSProofs.doubleContraction),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network, ``Equiv.arrowProdEquivProdArrow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network, ``Fintype.sum_prod_type'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_network),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network, ``TNLean.PEPS.graphInsertedBondNetwork_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network, ``TNLean.PEPS.graphSiteBondEndpointEquiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network, ``TNLean.PEPS.graphSiteBondEndpointEquiv_symm_head),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network, ``TNLean.PEPS.graphSiteBondEndpointEquiv_symm_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.group_legs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.localChange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.group_legs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondChange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.group_legs, ``TNLean.PEPS.prod_incident_eq_prod_edge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_legs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.group_legs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_legs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_legs, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.delta_network),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_legs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients, ``PEPSProofs.doubleContraction),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.normalized_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.normalized_coefficients, ``PEPSProofs.ReadoutBorn.normalizedContraction)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Change of basis on a finite graph and normalization per edge"
