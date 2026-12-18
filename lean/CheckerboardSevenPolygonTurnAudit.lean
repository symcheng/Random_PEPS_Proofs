import PEPSProofs.CheckerboardSevenPolygonTurn
import Lean

#print axioms PEPSProofs.ReadoutBorn.turn_fold_heading
#print axioms PEPSProofs.ReadoutBorn.polygon_last_heading
#print axioms PEPSProofs.ReadoutBorn.normalize_final_heading
#print axioms PEPSProofs.ReadoutBorn.normalize_displacement
#print axioms PEPSProofs.ReadoutBorn.normalize_initial_target
#print axioms PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes
#print axioms PEPSProofs.ReadoutBorn.polygonCount_closingCodes

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.turn_fold_heading,
    ``PEPSProofs.ReadoutBorn.polygon_last_heading,
    ``PEPSProofs.ReadoutBorn.normalize_final_heading,
    ``PEPSProofs.ReadoutBorn.normalize_displacement,
    ``PEPSProofs.ReadoutBorn.normalize_initial_target,
    ``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes,
    ``PEPSProofs.ReadoutBorn.polygonCount_closingCodes]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.polygon_last_heading, ``PEPSProofs.ReadoutBorn.polygonDirected_relativeScan_nodup),
    (``PEPSProofs.ReadoutBorn.polygon_last_heading, ``PEPSProofs.ReadoutBorn.foldl_turn_scanl),
    (``PEPSProofs.ReadoutBorn.polygon_last_heading, ``PEPSProofs.ReadoutBorn.turn_fold_heading),
    (``PEPSProofs.ReadoutBorn.polygon_last_heading, ``PEPSProofs.ReadoutBorn.step_add_two),
    (``PEPSProofs.ReadoutBorn.normalize_final_heading, ``PEPSProofs.ReadoutBorn.advanceTurn_change_origin_heading),
    (``PEPSProofs.ReadoutBorn.normalize_final_heading, ``PEPSProofs.ReadoutBorn.turn_fold_heading),
    (``PEPSProofs.ReadoutBorn.normalize_displacement, ``PEPSProofs.ReadoutBorn.advanceTurn_change_origin_heading),
    (``PEPSProofs.ReadoutBorn.normalize_displacement, ``PEPSProofs.ReadoutBorn.rotateGridPoint_zero),
    (``PEPSProofs.ReadoutBorn.normalize_initial_target, ``PEPSProofs.ReadoutBorn.rotateGridPoint),
    (``PEPSProofs.ReadoutBorn.normalize_initial_target, ``PEPSProofs.ReadoutBorn.step),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.polygonDirectedTraversal_simple_closure),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.accepted_pre_of_closed),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.accepts_simpleTurnBlock),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.normalize_final_heading),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.polygon_last_heading),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.turn_fold_heading),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.normalize_displacement),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.polygonDirectedTraversal_injective),
    (``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.closingCodes),
    (``PEPSProofs.ReadoutBorn.polygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes),
    (``PEPSProofs.ReadoutBorn.polygonCount_closingCodes, ``PEPSProofs.ReadoutBorn.normalize_initial_target)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for closing directions and rooted multiplicity"
