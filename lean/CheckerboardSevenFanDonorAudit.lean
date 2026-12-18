import PEPSProofs.CheckerboardSevenFanDonor
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.link_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.link_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.link_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.link_read
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.delivered_link
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_attach
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.delivered_pending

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.linkMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorDensity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_norm, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_unit, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.linkMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_read, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_read, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.link_read, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_read),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_link, ``MeasureTheory.lintegral_lintegral_swap),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_attach, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_attach, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the new density as an independent normalized purifying input"
