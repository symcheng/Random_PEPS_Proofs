import PEPSProofs.CheckerboardSevenRetainedPair
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.left_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.right_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_pair
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_two
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.left_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.left),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.left_pos, ``Matrix.PosSemidef.kronecker),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.right_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.right),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.right_pos, ``Matrix.PosSemidef.kronecker),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor, ``Measurable.eval_matrix),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_pair, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_pair, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_pair),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.right_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound, ``MeasureTheory.lintegral_lintegral_swap),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.left_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.first_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.half_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_half),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_eval),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_probeTrace_joint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_two),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.cost)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for independent virtual marginals at a two-gift recipient"
