import PEPSProofs.CheckerboardSevenBondExceptions
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_dark_table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dimer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_dark_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_dark_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_dark_table),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.transfer_cases),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_pair_table),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.transfer_cases),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sensitive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dark),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nonsensitive_fits, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the product comparison and classification of sensitive receipts."
