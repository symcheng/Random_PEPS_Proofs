import PEPSProofs.CheckerboardSevenBondShared
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.budget_mul
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.append
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared.append
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.budget_mul, ``mul_mul_mul_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.budget_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared.append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared.append, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.budget_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget, ``ENNReal.ofReal_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget, ``ENNReal.ofReal_le_ofReal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ofReal_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.of_rat, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_exp)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for two separate conditional moments sharing a product budget."
