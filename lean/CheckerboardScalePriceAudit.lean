import PEPSProofs.CheckerboardScaledPrices
import PEPSProofs.CheckerboardScaledRows
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.slack
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.row_comparison
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.signed_comparison
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.finite_prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.inverse_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curvature_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.root_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.row_lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.rowFactor_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.factor_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.factor_decreases
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_decreases
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.born_prices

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_comparison, ``PEPSProofs.ReadoutBorn.CheckerboardScale.slack),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.rowFactor_eq, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.inverse_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_decreases),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.factor_decreases),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.factor_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.rowFactor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curvature_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.born_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.prices_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Born row counts and covariance comparison"
