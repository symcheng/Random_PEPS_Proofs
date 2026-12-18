import PEPSProofs.CheckerboardSevenBondPlacement
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_pixel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.observe_pixel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_observe
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_alternates
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_coords
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cover
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_unique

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_pixel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.facing),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_pixel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.axes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_pixel, ``PEPSProofs.ReadoutBorn.readoutEightWindowSymmetry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.observe_pixel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_pixel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.observe_pixel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.observe),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.observe_pixel, ``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_observe, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.observe_pixel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_observe, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_observe, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripObs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_alternates, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_alternates, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_alternates, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.axes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_coords, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_coords, ``ZMod.natCast_zmod_val),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_coords),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cover, ``Nat.div_add_mod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match, ``PEPSProofs.ReadoutBorn.readoutEight_torusColor_eq_one_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fitsStrips),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_unique, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_match),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_unique, ``PEPSProofs.ReadoutBorn.readoutEight_matchingShape_unique)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Both strip orientations cover the torus and identify each connected support with its root fixed."
