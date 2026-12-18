import PEPSProofs.CheckerboardSevenBondParents
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_real
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowFactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorAt_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_rowChecks_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le, ``Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le, ``le_of_sq_le_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_rowChecks_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairedRows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le, ``Finset.card_eq_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le, ``Finset.card_eq_two),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_real, ``Rat.cast_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice_le, ``pow_le_one₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_power, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_power, ``PEPSProofs.ReadoutBorn.wickEightSpinLength_two_le_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.parentSum_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_le, ``Finset.sum_le_sum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The actual weighted site row with one or two possibly different parent spins and boundary prices."
