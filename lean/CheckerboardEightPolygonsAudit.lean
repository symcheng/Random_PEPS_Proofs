import PEPSProofs.CheckerboardEightPolygons
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.envelope_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one, ``Real.one_le_rpow_of_pos_of_le_one_of_nonpos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one, ``PEPSProofs.ReadoutBorn.CheckerboardEight.loss),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.envelope_one, ``PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.envelope_one, ``PEPSProofs.ReadoutBorn.contourPrefactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum, ``PEPSProofs.ReadoutBorn.readoutEight_polygonMass_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum, ``PEPSProofs.ReadoutBorn.checkerboard_polygon_tight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum, ``Real.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.polygon)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: simultaneous contour bounds for the two hole weights."
