import PEPSProofs.CheckerboardSevenSpliceScalar
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.block_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.initial_product
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.charge_chain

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.block_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.blockOutput),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.block_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.block_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.expose_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.block_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.block_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.blockCost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_chain, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial_product),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_chain, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_chain, ``Finset.sdiff_union_of_subset)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for charging the actual subregion after dropping every outgoing direction"
