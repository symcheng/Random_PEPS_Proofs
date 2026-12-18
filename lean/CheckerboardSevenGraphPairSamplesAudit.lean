import PEPSProofs.CheckerboardSevenGraphPairSamples
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_normal
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.black_normal
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pull_twice
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_joint
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_preserving, ``MeasureTheory.measurePreserving_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_coord),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_slots_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.black_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.normalized_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.black_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.slots_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_replace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_normal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.black_normal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pull_twice, ``MeasureTheory.MeasurePreserving.lintegral_comp),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pull_twice, ``Measurable.lintegral_prod_right'),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_joint, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_normal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull, ``PEPSProofs.ReadoutBorn.SevenBoundary.pull_twice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_pull, ``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for independent graph samples and the factor seven from the internal edge"
