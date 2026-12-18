import PEPSProofs.CheckerboardEightBernoulli
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.event_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.event_fiber
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.event_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.site_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_sum, ``Finset.prod_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_fiber, ``PEPSProofs.ReadoutBorn.componentExterior_compl_eq_closedSupport),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_fiber, ``Finset.prod_union),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_fiber, ``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.event_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.event_bound, ``Finset.sum_le_sum_of_injOn),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass, ``PEPSProofs.ReadoutBorn.CheckerboardEight.event_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass, ``PEPSProofs.ReadoutBorn.CheckerboardEight.event_fiber),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass, ``PEPSProofs.ReadoutBorn.CheckerboardEight.event_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass, ``PEPSProofs.ReadoutBorn.sum_by_exteriorRootComponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass, ``PEPSProofs.ReadoutBorn.root_mem_replicaRootComponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.root_mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.siteMass_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_sum, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.component)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: nonuniform Bernoulli root clusters."
