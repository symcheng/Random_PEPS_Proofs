import PEPSProofs.CheckerboardSevenBondPrices
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spin_log_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant_le, ``Real.exp_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.capTargets),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp, ``Real.exp_nat_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spin_log_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spin_log_bound, ``Real.log_le_iff_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_count, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_count, ``Finset.card_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_count, ``PEPSProofs.ReadoutBorn.WickEightSixOrbitIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCap_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Fourteen dual price caps and the conditional site inequality for the 2,072 integer tests."
