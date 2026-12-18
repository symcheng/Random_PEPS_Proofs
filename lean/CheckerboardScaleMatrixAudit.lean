import PEPSProofs.CheckerboardScaledMatrix
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.root_view
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_coordinate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_numerator
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.cancel_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_fixed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_site
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_square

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at, ``PEPSProofs.gaussianGraphSplit_measurePreserving),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at, ``PEPSProofs.splitFreshVertex_symm_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at, ``PEPSProofs.splitFreshVertex_symm_off_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_eq_fullSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_trace_fullSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_eq_sliceSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_trace_sliceSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view, ``PEPSProofs.ReadoutBorn.checkerboard_unmeasuredRoot_gram),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_coordinate, ``PEPSProofs.ReadoutBorn.checkerboardCoordinate_eq_rectangular),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_coordinate, ``PEPSProofs.ReadoutBorn.checkerboardBath_pairing_eq_rowOutput),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed, ``PEPSProofs.ReadoutBorn.checkerboardExteriorBornWeight_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed, ``PEPSProofs.ReadoutBorn.checkerboardRootInputCoefficient_congr_off_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_congr_off_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_sub),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_numerator, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_coordinate),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_numerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root, ``PEPSProofs.ReadoutBorn.CheckerboardScale.cancel_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root, ``PEPSProofs.ReadoutBorn.checkerboard_active_insertion_psd),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_trace_fullSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_at_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.ReadoutBorn.checkerboard_matrix_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.gaussianGraph_partialContraction_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history, ``PEPSProofs.FrontierFive.Cut.cutGram_trace_ne_zero_of_partialContraction_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_square, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_history)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the original Gaussian matrix square"
