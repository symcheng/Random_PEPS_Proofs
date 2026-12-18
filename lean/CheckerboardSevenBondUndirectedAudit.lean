import PEPSProofs.CheckerboardSevenBondUndirected
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_conj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_comm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_bounded
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rightSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMatch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj, ``PEPSProofs.ReadoutBorn.wickMatchingWeight_eq_ite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_conj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.leftSpin_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm, ``Complex.norm_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_comm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_comm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_comm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_bounded, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one, ``PEPSProofs.ReadoutBorn.wickEightSixOrbits_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_bounded),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.mem_wickEightOrbit_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.wickEightOrbit_eq_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.wickEightOrbit_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``Finset.sum_equiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance, ``PEPSProofs.ReadoutBorn.wickEightSixOrbitSize_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_parent),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_comm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Endpoint reversal, upper gauge bounds and detailed balance for exact orbit masses."
