import PEPSProofs.CheckerboardSevenPointGifts
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_mean
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.zero_point
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.one_point
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_point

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_mean, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_point, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_point, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_point, ``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_point, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_point, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the three independent-input singleton moments including the zero set of the inverse"
