import PEPSProofs.CheckerboardSevenBondSpin
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.matching_legs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin_ends
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spins_to_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matching_legs, ``PEPSProofs.ReadoutBorn.wickMatchingWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matching_legs, ``PEPSProofs.ReadoutBorn.wickDelta),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.matching_legs, ``Finset.prod_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.matching_legs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``Equiv.piComm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product, ``Fintype.sum_equiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin_ends, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin_ends, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin_ends, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spins_to_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteSpin_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spins_to_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.legSpin_ends),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spins_to_edges, ``TNLean.PEPS.prod_incident_eq_prod_edge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integrable, ``MeasureTheory.Integrable.fintype_prod_dep),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.slotProduct_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spins_to_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedNetwork_integral, ``MeasureTheory.integral_fintype_prod_eq_prod)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Fixed-label Gaussian network, endpoint traces and spin fields on the original graph."
