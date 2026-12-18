import PEPSProofs.CheckerboardSevenRetainedReceiver
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_both
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver_pos, ``PEPSProofs.gaussianProbeMatrix_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows, ``MeasureTheory.lintegral_prod_symm),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows, ``MeasureTheory.lintegral_prod),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.moment_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.receiver_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer, ``MeasureTheory.lintegral_const_mul'),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.dimerMoment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.dimerMoment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.sender_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_both, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_both, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_tensor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_both),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.lift_dimer),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_linear),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_both),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.both_to_dimer, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_twins)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the internal bond of a receiving dimer with one or two contracted white inputs"
