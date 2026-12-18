import PEPSProofs.CheckerboardSevenPointProbe
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_probe
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.probe_average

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.rawRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.incoming),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.probe_matrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram, ``PEPSProofs.gaussianProbeTrace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram, ``Matrix.trace_mul_comm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_probe, ``PEPSProofs.ReadoutBorn.SevenBoundary.pointMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_probe, ``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_probe),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average, ``MeasureTheory.lintegral_lintegral_swap),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.probe_average, ``Matrix.posSemidef_self_mul_conjTranspose)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the singleton probe for arbitrary incoming purifications with trace one almost surely"
