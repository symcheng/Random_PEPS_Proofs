import PEPSProofs.CheckerboardSevenRetainedSender
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_pos, ``Matrix.PosSemidef.partialTraceLeft),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_trace, ``Matrix.trace_partialTraceLeft),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.cost),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_probeTrace_joint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_one),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.cost)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one contracted Gaussian sender and a measured singleton"
