import PEPSProofs.CheckerboardSevenGraphPairArrays
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_emission
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_density
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_trace
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_average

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_emission, ``PEPSProofs.ReadoutBorn.SevenBoundary.incoming),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_emission, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_emission, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_emission, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_density, ``PEPSProofs.ReadoutBorn.SevenBoundary.incoming),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_density, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_density, ``Matrix.mul_kronecker_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.probe_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_density),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.draws_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_measurable, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_average, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_average, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_average, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_average, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_average, ``MeasureTheory.lintegral_prod_symm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for contraction with the white array and the full joint incoming Gram"
