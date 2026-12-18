import PEPSProofs.CheckerboardSevenBondSites
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_update
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair, ``TNLean.PEPS.edgeLeftIncident),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_pair, ``TNLean.PEPS.edgeRightIncident),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_trace, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_one, ``Fintype.prod_boole),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unitCoeff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leg_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_update, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_update, ``Function.update_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_update, ``Function.update_of_ne),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictTo)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Identity background and transposed bond coordinates on a general finite graph"
