import PEPSProofs.CheckerboardSevenBondTriple
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.three_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.product_of_rat
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.from_dimer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.to_dimer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.three_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.three_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.three_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_of_rat, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_of_rat, ``ENNReal.ofReal_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.from_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.three_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.from_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.product_of_rat),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.from_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.to_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_table),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.to_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.to_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.to_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for three-site transfers in both directions between a singleton and a dimer."
