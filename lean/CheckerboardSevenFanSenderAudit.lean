import PEPSProofs.CheckerboardSevenFanSender
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.packed_radius
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed_one
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_sending
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sending_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sending_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.draw_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sender_split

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.packed_radius, ``PEPSProofs.ReadoutBorn.SevenBoundary.packed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.packed_radius, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed, ``PEPSProofs.ReadoutBorn.SevenBoundary.packed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_packed_one),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_rotate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dataGram_rotate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_sending, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_sending, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.packed_radius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_norm, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.sending_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sending_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.draw_preserving, ``PEPSProofs.gaussianRotateRows_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.weighted_transfer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_sending),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.sending_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.sending_rotate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.draw_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sender_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_bound)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Gaussian sending cost and marked direction with all remaining legs split"
