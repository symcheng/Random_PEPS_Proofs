import PEPSProofs.CheckerboardScaledHaar
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.factor_eq_rowFactor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_dim
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.site_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.start_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.split_measured
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.single_endpoint
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor, ``PEPSProofs.ReadoutBorn.CheckerboardScale.factor_eq_rowFactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_dim),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor, ``PEPSProofs.ReadoutBorn.CheckerboardScale.start_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.start_product, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.start_product, ``PEPSProofs.ReadoutBorn.CheckerboardScale.site_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_product, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_product, ``PEPSProofs.ReadoutBorn.CheckerboardScale.site_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_product, ``PEPSProofs.ReadoutBorn.checkerboardSpectatorCut_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.split_measured, ``PEPSProofs.ReadoutBorn.CheckerboardScale.start_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.split_measured, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.single_endpoint, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.single_endpoint, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_dim),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price, ``PEPSProofs.ReadoutBorn.checkerboard_rootOnly_data),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price, ``PEPSProofs.ReadoutBorn.CheckerboardScale.single_endpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price, ``PEPSProofs.ReadoutBorn.CheckerboardScale.startAt_dim)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the original Haar product and the root trace correction"
