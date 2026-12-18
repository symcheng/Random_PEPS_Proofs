import PEPSProofs.CheckerboardSevenRetainedJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_cost
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_triple
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.paired_charge
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.joint_triple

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_cost, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_probe),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.triple),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_conditional),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_cost),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.paired_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.paired_charge, ``ENNReal.mul_rpow_of_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.paired_charge, ``Real.exp_add),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.joint_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.triple),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.joint_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.paired_charge),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.joint_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.traced_triple),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.joint_triple, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the mixed and traced three-site Gaussian estimates for a sending dimer"
