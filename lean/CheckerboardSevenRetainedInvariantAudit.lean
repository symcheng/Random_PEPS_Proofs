import PEPSProofs.CheckerboardSevenRetainedInvariant
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_evaluation
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_rotated
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rotated_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_evaluation, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_rotated, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rotated_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_evaluation),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rotated_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rotated_eq, ``MeasureTheory.MeasurePreserving.lintegral_comp),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rotated_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_rotated),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.transfer, ``MeasureTheory.lintegral_lintegral_swap)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for weighted transfer under joint invariance"
