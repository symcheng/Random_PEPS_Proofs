import PEPSProofs.CheckerboardSevenGraphPairStep
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_bill_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairRate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.restPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.restPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for paired dimer moves under the nine positive-arrival estimates"
