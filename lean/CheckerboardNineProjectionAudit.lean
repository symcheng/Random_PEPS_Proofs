import PEPSProofs.CheckerboardNineProjection
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.select_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.row_energy
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.projected_norm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.selected_moment

#print axioms PEPSProofs.ReadoutBorn.ReadoutGraphDimer.squared_dimerScale
#print axioms PEPSProofs.ReadoutBorn.ReadoutGraphDimer.measurePreserving_uniformDimerCutGaussian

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.select_rows, ``PEPSProofs.ReadoutBorn.CheckerboardNine.select),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.select_rows, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.select_rows, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pick),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_energy, ``PEPSProofs.ReadoutBorn.CheckerboardNine.replicateRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_energy, ``PEPSProofs.ReadoutBorn.CheckerboardNine.liftRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_energy, ``PEPSProofs.ReadoutBorn.dimerGaussianSubarray),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_norm, ``PEPSProofs.ReadoutBorn.CheckerboardNine.row_energy),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_norm, ``PEPSProofs.ReadoutBorn.readoutDimerVector_norm_sq_scale),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_norm, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.squared_dimerScale),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment, ``PEPSProofs.ReadoutBorn.dimerGaussianSubarray_measurePreserving),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment, ``PEPSProofs.ReadoutBorn.measurable_readoutDimerVector_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment, ``PEPSProofs.ReadoutBorn.readoutDimerMoment_le_pure),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment, ``PEPSProofs.ReadoutBorn.readoutDimerPure_norm_dimensionEnergy),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.select_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_norm),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.projected_moment),
    (``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.measurePreserving_uniformDimerCutGaussian, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.dimerEndpointGaussian_measurePreserving)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for nine-dimensional physical-row projections and the joint Gaussian law"
