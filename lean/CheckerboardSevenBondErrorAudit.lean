import PEPSProofs.CheckerboardSevenBondError
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_identity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_identity, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_identity, ``PEPSProofs.ReadoutBorn.sharp_binary_weighted_conditionalReport_difference),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_identity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_bound, ``Finset.abs_sum_le_sum_abs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios, ``PEPSProofs.ReadoutBorn.bornTiltWeight)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Frozen history, exact binary prefactor and two exterior ratios."
