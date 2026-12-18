import PEPSProofs.CheckerboardScaledTrace
import PEPSProofs.CheckerboardScaledScalar
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_sub
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_at_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_fixed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_measurable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_rotate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_history
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_square

#print axioms PEPSProofs.ReadoutBorn.cbWard_scalar_state
#print axioms PEPSProofs.ReadoutBorn.cbWard_inserted_rotate
#print axioms PEPSProofs.ReadoutBorn.cbWard_weighted_haar
#print axioms PEPSProofs.ReadoutBorn.cbWard_scalar_haar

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
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_state, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_eq_rectangular),
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_state, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_cutState),
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_state, ``PEPSProofs.FrontierFive.Cut.selectedState_eq_contactLocalOutput),
    (``PEPSProofs.ReadoutBorn.cbWard_inserted_rotate, ``PEPSProofs.ReadoutBorn.activeInsertion_trace_real_ratio),
    (``PEPSProofs.ReadoutBorn.cbWard_inserted_rotate, ``PEPSProofs.FrontierFive.Cut.childCutGram_trace_rotatedEndpointRows),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.ReadoutBorn.cbStart_compressed_state),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.ReadoutBorn.checkerboardFamilyRotation_invariant),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.ReadoutBorn.cbStart_rotated_energy),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.ReadoutBorn.checkerboard_starting_commute),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.ReadoutBorn.cbStartQ_surjective),
    (``PEPSProofs.ReadoutBorn.cbWard_weighted_haar, ``PEPSProofs.FrontierFive.Cut.weighted_haar_of_measurePreserving),
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_haar, ``PEPSProofs.ReadoutBorn.cbWard_weighted_haar),
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_haar, ``PEPSProofs.ReadoutBorn.cbWard_scalar_rotate),
    (``PEPSProofs.ReadoutBorn.cbWard_scalar_haar, ``PEPSProofs.ReadoutBorn.cbWard_scalar_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_score, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_sub),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_score, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_cutState),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_sub, ``PEPSProofs.ReadoutBorn.checkerboardChildMarginal_sub),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_zero, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_sub),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_at_root, ``PEPSProofs.ReadoutBorn.CheckerboardScale.cancel_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_at_root, ``PEPSProofs.ReadoutBorn.checkerboard_active_insertion_psd),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_at_root, ``PEPSProofs.ReadoutBorn.checkerboardInsertion_trace_fullSample),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_at_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardScale.exterior_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_input_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_view),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site, ``PEPSProofs.ReadoutBorn.checkerboardRootInputCoefficient_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_measurable, ``PEPSProofs.ReadoutBorn.measurable_cbWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_measurable, ``PEPSProofs.ReadoutBorn.checkerboard_squares_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable, ``PEPSProofs.ReadoutBorn.checkerboard_trace_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.integrate_at),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.gaussianGraph_partialContraction_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history, ``PEPSProofs.FrontierFive.Cut.cutGram_trace_ne_zero_of_partialContraction_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_rotate, ``PEPSProofs.ReadoutBorn.cbWard_inserted_rotate),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_rotate, ``PEPSProofs.FrontierFive.Cut.childCutGram_trace_rotatedEndpointRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_factor, ``PEPSProofs.ReadoutBorn.cbWard_scalar_state),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_factor, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_rotate),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.CheckerboardScale.plan_list),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.cbWard_weighted_haar),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar, ``PEPSProofs.ReadoutBorn.checkerboardStartingPlanAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_haar),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.trace_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_history, ``PEPSProofs.ReadoutBorn.CheckerboardScale.split_measured),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_square, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_history)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the original Gaussian scalar square"
