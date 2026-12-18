import PEPSProofs.CheckerboardEightDimerCharge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.charge_inactive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.radial_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active, ``PEPSProofs.ReadoutBorn.CheckerboardEight.small_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_beta),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardEight.pairCap),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.single_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lower_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.block_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.radial_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair, ``ENNReal.ofReal_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair, ``ENNReal.ofReal_pow)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 active and inactive pair costs for opposite colors"
