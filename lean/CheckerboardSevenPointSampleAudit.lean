import PEPSProofs.CheckerboardSevenPointSample
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_coord
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mirror_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mirror_coord
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_coord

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_preserving, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.restrictGaussian_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_preserving, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_preserving, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_preserving, ``PEPSProofs.FrontierFive.Cut.endpointSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_coord, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_coord, ``PEPSProofs.FrontierFive.Cut.endpointSample_coordinate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving, ``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_preserving, ``MeasureTheory.measurePreserving_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.subDraw_coord),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.siteDraw_coord, ``PEPSProofs.ReadoutBorn.SevenBoundary.mirror_coord)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the exact law of distinct conjugated coordinates of a fresh graph site"
