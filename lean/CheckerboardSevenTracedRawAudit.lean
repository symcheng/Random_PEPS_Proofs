import PEPSProofs.CheckerboardSevenTracedRaw
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_raw_eval
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_moment
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_raw_eval
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_moment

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerFastBellRows_eq_step_of),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerKernelBellStep_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_raw_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_raw_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.oneRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_raw_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerFastCachedBellTable),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_raw_eval),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerFastCachedBellTable_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerSpectralAngle_nat_lintegral_eq_table),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.rows_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerFastBellRows_eval),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerBellCycleRows_valid),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerCachedTraceTable_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.dimerWishartTraceTable_reduced_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_raw_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.twoRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_raw_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_raw_eval),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pairTable_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerSpectralAngle_nat_lintegral_eq_table)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the short Bell certificates for the traced angles."
