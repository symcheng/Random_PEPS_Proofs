import PEPSProofs.CheckerboardSevenSpliceDeposit
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.deposited_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.split_payment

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.reduced),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.overlay),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.mark),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.others),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port, ``PEPSProofs.ReadoutBorn.SevenBoundary.Cross),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.deposited_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.nextMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.deposited_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_payment, ``MeasureTheory.lintegral_const_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_payment, ``MeasureTheory.lintegral_mul_const),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_payment, ``MeasureTheory.lintegral_mono_ae)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for returning a retained leg to native boundary coordinates and separating its payment"
