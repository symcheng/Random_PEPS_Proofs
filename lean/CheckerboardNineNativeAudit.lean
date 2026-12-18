import PEPSProofs.CheckerboardNineNative
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.copied_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.copied_endpoint
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_trace
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_energy_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_rows, ``PEPSProofs.ReadoutBorn.CheckerboardNine.copied),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_rows, ``PEPSProofs.ReadoutBorn.bornDefectRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_endpoint, ``PEPSProofs.ReadoutBorn.CheckerboardNine.replicateRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_endpoint, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.dimerEndpointGaussian),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio, ``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio, ``PEPSProofs.ReadoutBorn.CheckerboardNine.copied_endpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.exists_nativeGaussianDimerRatio),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_trace, ``PEPSProofs.ReadoutBorn.readoutCutIso_measurePreserving),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_trace, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_trace, ``PEPSProofs.FrontierFive.Cut.cutGram_trace_ne_zero_of_partialContraction_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_energy_le, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_ratio),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.selected_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.measurePreserving_uniformDimerCutGaussian),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.readoutCutIso_symm_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.readoutCutIso_symm_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_energy_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Fourth moment on the actual active pair with measured physical rows"
